# Input/output ✓-tock checks

Run the scoped Isabelle2025 build from the repository root with Python 3.

```sh
python3 IOTickTock/check_isabelle.py --isabelle /path/to/bin/isabelle
```

Omit `--isabelle` if the command is on PATH. The script reads the working
tree, creates temporary sessions and runs `isabelle build`. The original
ROOT file and Isabelle2018 dependencies remain in place.

The build covers the 97 completed lemma declarations from Core (12),
Basic_Ops (6), Prefix (7), ExtChoice (1), SeqComp (1) and Deadline (70)
at `eef96fb`, plus the two theories below. In the temporary copy the
script updates syntax, proof variables, Metis options and a fold reference.
It simplifies one Interrupt tactic and uses TT1 of renaming for the local
singleton-refusal proof in Deadline. It selects direct imports, including
Hiding through HidingTT_wf and two TT1 derivative lemmas from ParComp.
This checks only the IO theories and their selected dependencies.

## Deadline

[DeadlineAudit](DeadlineAudit.thy) checks the negation of the unfinished
well-formedness claim at the end of the original Deadline theory.
A final refusal of Tock is well formed. The current definition allows
that refusal followed immediately by Tock. The two lemmas give the trace
and singleton-process witnesses for the same claim. The branch leaves
the definition unchanged. The separate priority construction is unaffected.

## Conformance

[TiocoAudit](TiocoAudit.thy) examines Lemma 5.12 and Theorem 5.13 of
[Testing using CSP Models: Time, Inputs, and Outputs](https://doi.org/10.1145/3572837).
It interprets input-enabledness as the refusal bound on IOTT histories
on p. 17:21. The theory checks three explicit denotations for
well-formedness, TT0–TT3, IOTT0 and the bound. None contains a refusal.

* `termination_gap` allows immediate termination outside the specification.
* `input_gap` allows an extra request even when termination is also checked.

Both pass the next-output, quiescence and time comparison while violating
suspension inclusion and IOTT refinement. A stronger requirement that
every state accept every input would need a separate analysis.
