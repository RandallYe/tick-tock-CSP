theory TiocoAudit
  imports IOTickTock_Core
begin

text \<open>Independent, finite IOTT denotations for discussion of Lemma 5.12
and Theorem 5.13. Only response is an output. The inputs here are IOTT
sets already, so no second output augmentation is applied.\<close>

datatype channel = Request | Response
datatype label = Seen "channel ttevent" | Quiet

fun project :: "channel tttrace \<Rightarrow> label list" where
  "project [] = []" |
  "project (ObsEvent e # s) = Seen e # project s" |
  "project (Ref X # s) =
    (if {Event Response, Tick} \<subseteq> X then Quiet # project s else [])"

definition words_of :: "channel ttprocess \<Rightarrow> label list set" where
  "words_of P = project ` P"

definition enabled_by_refusal :: "channel ttprocess \<Rightarrow> bool" where
  "enabled_by_refusal P =
    (\<forall>s\<in>P. \<forall>X. Ref X \<in> set s \<longrightarrow> X \<subseteq> {Event Response, Tick})"

definition compares :: "label set \<Rightarrow> channel ttprocess \<Rightarrow> channel ttprocess \<Rightarrow> bool" where
  "compares E Q P = (\<forall>w\<in>words_of P. \<forall>e\<in>E.
    w @ [e] \<in> words_of Q \<longrightarrow> w @ [e] \<in> words_of P)"

definition checked :: "label set" where
  "checked = {Seen (Event Response), Seen Tock, Quiet}"

definition tioco :: "channel ttprocess \<Rightarrow> channel ttprocess \<Rightarrow> bool" where
  "tioco Q P = (enabled_by_refusal Q \<and> compares checked Q P)"

definition answer :: "channel ttprocess" where
  "answer = {[], [ObsEvent (Event Response)], [ObsEvent (Event Response), ObsEvent Tick]}"

definition finish :: "channel ttprocess" where
  "finish = {[], [ObsEvent Tick]}"

definition both :: "channel ttprocess" where
  "both = answer \<union> {[ObsEvent (Event Request)], [ObsEvent (Event Request), ObsEvent Tick]}"

definition valid :: "channel ttprocess \<Rightarrow> bool" where
  "valid P = ((\<forall>s\<in>P. ttWF s) \<and> TT0 P \<and> TT1 P \<and> TT2 P \<and> TT3 P
    \<and> IOTT0 {Response} P \<and> enabled_by_refusal P)"

lemma prefixes:
  "x \<lesssim>\<^sub>C [] \<longleftrightarrow> x = []"
  "x \<lesssim>\<^sub>C (ObsEvent e # s) \<longleftrightarrow>
    x = [] \<or> (\<exists>t. x = ObsEvent e # t \<and> t \<lesssim>\<^sub>C s)"
  by (cases x; auto) (cases x; auto; case_tac a; auto)

lemma refusal_free:
  assumes "\<forall>s\<in>P. \<forall>X. Ref X \<notin> set s"
  shows "TT2 P \<and> TT3 P \<and> enabled_by_refusal P"
proof -
  have no: "\<And>r X s. r @ Ref X # s \<notin> P" using assms by force
  show ?thesis using assms unfolding TT2_def TT3_def enabled_by_refusal_def
    by (auto simp: no)
qed

lemma healthy: "valid answer" "valid finish" "valid both"
  unfolding valid_def both_def answer_def finish_def
  by (auto simp: TT0_def TT1_def IOTT0_def prefixes
      intro!: conjunct1[OF refusal_free] conjunct1[OF conjunct2[OF refusal_free]]
              conjunct2[OF conjunct2[OF refusal_free]])

lemma termination_gap:
  "enabled_by_refusal answer \<and> tioco finish answer \<and>
   \<not> words_of finish \<subseteq> words_of answer \<and> \<not> finish \<subseteq> answer"
  by (auto simp: tioco_def enabled_by_refusal_def compares_def words_of_def
        checked_def finish_def answer_def)

lemma input_gap:
  "enabled_by_refusal answer \<and> tioco both answer \<and>
   compares (insert (Seen Tick) checked) both answer \<and>
   \<not> words_of both \<subseteq> words_of answer \<and> \<not> both \<subseteq> answer"
  by (auto simp: tioco_def enabled_by_refusal_def compares_def words_of_def
        checked_def both_def answer_def)
end
