module

public import ArchivedTheorem94Statement
public import PublicationFormalization.H1053.FixedAvoidProductsManuscript

namespace PublicationFormalization.H1053

variable {K I : Type*} [Field K] [Infinite K] [Fintype I]

public theorem h1053CompanionTheorem94 : H1053Comparison94Statement K I := by
  intro cs hn G hg hdeg hr δ hmin hN b hb havoid
  exact h1053FixedAvoidProducts_manuscript cs hn G hg hdeg hr δ hmin hN b hb havoid

#print axioms h1053CompanionTheorem94

end PublicationFormalization.H1053
