theory DeadlineAudit imports IOTickTock_Deadline begin

lemma deadline_miss_counterexample:
  "ttWF [Ref {Tock}] \<and>
   [Ref {Tock}, ObsEvent Tock] \<in> add_deadline_miss_trace [Ref {Tock}] \<and>
   \<not> ttWF [Ref {Tock}, ObsEvent Tock]"
  by auto

lemma deadline_process_counterexample:
  "\<exists>P. (\<forall>x\<in>P. ttWF x) \<and> (\<exists>x\<in>add_deadline_miss P. \<not> ttWF x)"
  unfolding add_deadline_miss_def
  by (rule exI[where x="{[Ref {Tock}]}"], rule conjI, simp, rule bexI[where x="[Ref {Tock}, ObsEvent Tock]"], auto)
end
