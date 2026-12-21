module

public import Covering17.Family0
public import Covering17.Family1
public import Covering17.Normalize9

@[expose] public section

theorem Link9.localLaw : Link9.LocalLaw :=
  Link9.local_of_noCandidate (Link9.Batch.close_all Link9.Family0.checked Link9.Family1.checked)
