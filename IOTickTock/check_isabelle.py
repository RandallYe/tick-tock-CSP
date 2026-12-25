"""Check the six IOTickTock theories and both audits with Isabelle2025."""

import argparse
from pathlib import Path
import subprocess
import tempfile


OPERATORS = ("Core", "Basic_Ops", "Prefix", "ExtChoice", "SeqComp")


def read(repository, path):
    return (repository / path).read_text(encoding="utf-8")


def source(repository, family, name):
    return read(repository, f"{family}/{family}_{name}.thy")


def port(family, name, text):
    """Adapt syntax and proofs while preserving definitions and propositions."""
    text = text.replace("hide_lams", "opaque_lifting")
    if family == "IOTickTock":
        if name == "Core":
            # Import the operator theories directly instead of the umbrella.
            return text.replace(
                "imports TickTock.TickTock\n",
                "imports TickTock.TickTock_ExtChoice TickTock.TickTock_Prefix "
                "TickTock.TickTock_SeqComp\n",
            )
        return text

    text = text.replace("{*", r"\<open>").replace("*}", r"\<close>")
    if name == "Hiding":
        # Only the definitions and HidingTT_wf are used by Deadline.
        return text.split("lemma TT0_Hiding:")[0] + "end\n"
    if name == "Interrupt":
        # The induction now closes with auto alone.
        lines = text.splitlines(keepends=True)
        lines[432] = lines[432].replace(", fastforce+", "")
        return "".join(lines)
    if name == "Core":
        # After auto substitutes equal events, Isabelle2025 retains x.
        lines = text.splitlines(keepends=True)
        for number in (406, 413, 476):
            lines[number - 1] = lines[number - 1].replace("[y]", "[x]")
        lines[681] = lines[681].replace("case_tac y", "case_tac x")
        return "".join(lines)
    if name == "ExtChoice":
        # Instantiate the locale with the already proved commutativity witness.
        anchor = "lemma ReplicatedExtChoice_empty:"
        interpretation = (
            r'interpretation ext_fold: comp_fun_commute "(\<box>\<^sub>C)" '
            "by (rule ExtChoice_comp_fun_commute)\n\n"
        )
        return text.replace(anchor, interpretation + anchor).replace(
            "Finite_Set.comp_fun_commute.fold_insert", "ext_fold.fold_insert"
        )
    return text


def deadline(repository):
    """Adapt imports and a local proof for Isabelle2025."""
    text = source(repository, "IOTickTock", "Deadline")
    lines = text.splitlines(keepends=True)
    if "using refusal_at_start" not in lines[1010] or "then have Z'_in_P" not in lines[1042]:
        raise ValueError("Expected the singleton refusal proof at lines 1010–1042")
    lines[1] = lines[1].replace(
        '"TickTock-FL.TickTock_Pri"',
        "TickTock_Pri TickTock.TickTock_Hiding TickTock.TickTock_Renaming "
        "TickTock.TickTock_Interrupt TTDerivatives",
    )
    # Isabelle2025 rewrites the singleton append before the old Isar
    # 'show' step. Prove the same local fact directly by TT1 renaming.
    lines[1009:1042] = [r"""  have smaller: "\<And>X Y. [[X]\<^sub>R] \<in> RenamingTT P OtherEvent \<Longrightarrow>
    Z \<subseteq> X \<union> Y \<Longrightarrow> {e \<in> X. e \<noteq> Tock} = {e \<in> Y. e \<noteq> Tock} \<Longrightarrow>
    [[Z]\<^sub>R] \<in> RenamingTT P OtherEvent"
  proof -
    fix X Y
    assume x: "[[X]\<^sub>R] \<in> RenamingTT P OtherEvent"
    assume "Z \<subseteq> X \<union> Y" "{e \<in> X. e \<noteq> Tock} = {e \<in> Y. e \<noteq> Tock}"
    then have "[[Z]\<^sub>R] \<lesssim>\<^sub>C [[X]\<^sub>R]" using Tock_Timelock_notin_Z by auto
    then show "[[Z]\<^sub>R] \<in> RenamingTT P OtherEvent"
      using TT1_Renaming[OF TT1_P] x unfolding TT1_def by blast
  qed
  have "[[Z]\<^sub>R] \<in> RenamingTT P OtherEvent"
    using refusal_at_start unfolding TimeSyncInterruptTT_def
    by (auto simp add: Cons_eq_append_conv; blast intro: smaller)
"""]
    return "".join(lines).replace("hide_lams", "opaque_lifting")


def prepare(repository, root):
    """Keep all generated theories and session files outside the checkout."""
    base = root / "TickTock"
    io = root / "IOTickTock"
    base.mkdir()
    io.mkdir()
    dependencies = OPERATORS + ("Interrupt", "Renaming", "Hiding")
    for family, directory, names in (
        ("TickTock", base, dependencies),
        ("IOTickTock", io, OPERATORS),
    ):
        for name in names:
            text = port(family, name, source(repository, family, name))
            (directory / f"{family}_{name}.thy").write_text(text, encoding="utf-8")
    priority = read(repository, "TickTock-FL/TickTock_Pri.thy").replace(
        "TickTock.TickTock Utils.Event_Priority", "TickTock.TickTock_Core Event_Priority"
    )
    # Include the actual proofs of TT1_init_event and TT1_init_tock.
    par = source(repository, "TickTock", "ParComp")
    derivatives = par[par.index("lemma TT1_init_event:"):par.index("lemma TT3w_TT1_init_tock:")]
    auxiliary = {
        "Event_Priority": read(repository, "Utils/Event_Priority.thy"),
        "TickTock_Pri": priority,
        "TTDerivatives": "theory TTDerivatives imports TickTock.TickTock_Core begin\n"
        + derivatives + "end\n",
        "IOTickTock_Deadline": deadline(repository),
        "DeadlineAudit": read(repository, "IOTickTock/DeadlineAudit.thy"),
        "TiocoAudit": read(repository, "IOTickTock/TiocoAudit.thy"),
    }
    for name, text in auxiliary.items():
        (io / f"{name}.thy").write_text(text, encoding="utf-8")
    (root / "ROOT").write_text(
        "session TickTock in TickTock = HOL +\n  theories\n"
        + "".join(f"    TickTock_{op}\n" for op in dependencies)
        + "session DeadlineIO in IOTickTock = HOL +\n  sessions TickTock\n  theories\n"
        + "".join(f"    IOTickTock_{op}\n" for op in OPERATORS)
        + "    IOTickTock_Deadline\n    DeadlineAudit\n    TiocoAudit\n",
        encoding="utf-8",
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--isabelle", default="isabelle")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        prepare(Path(__file__).resolve().parents[1], Path(directory))
        subprocess.run(
            [args.isabelle, "build", "-o", "threads=4", "-d", directory, "DeadlineIO"],
            check=True,
        )


if __name__ == "__main__":
    main()
