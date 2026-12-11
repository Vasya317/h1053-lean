module

public import PublicationFormalization.H1053.F05CoverTransport
public import PublicationFormalization.H1053.F05B5ResidualCoverPlan

namespace PublicationFormalization.H1053

/-- For fixed quadratic count `m`, check the two linear counts at the
threshold. Below the lower endpoint, replace each deleted linear block
by all of its direct columns. Above the upper one, retain its old blocks. -/
public theorem f05ThreeBlockCoverPoint_of_endpoints {K : Type*} [Field K]
    {n : Nat} (cap : F06Exponent n) (u H M P m l p : Nat)
    (hN : u + 2 ≤ f06Weight cap) (hM : 0 < M) (hP : 0 < P)
    (hpcard : Fintype.card (F06LayerIndex cap 1) = P)
    (hw : H ≤ m * M + l * P + p)
    (ends : ∀ a ≤ f05CeilDiv H M, ∀ b,
      (b = (H - a * M) / P ∨ b = f05CeilDiv (H - a * M) P) →
      F05ThreeBlockCoverPoint K cap u a b (H - a * M - b * P)) :
    F05ThreeBlockCoverPoint K cap u m l p := by
  obtain ⟨a,b,d,hgrid,ham,hbl,hdp,_⟩ := f05MinimalCoverGrid_subcounts H M P m l p hP hM hw
  have hinfo : a ≤ f05CeilDiv H M ∧ b ≤ f05CeilDiv (H - a * M) P ∧ d = H - a * M - b * P := by
    change (a,b,d) ∈ (List.range (f05CeilDiv H M + 1)).flatMap (fun x =>
      (List.range (f05CeilDiv (H - x * M) P + 1)).map fun y => (x,y,H - x * M - y * P)) at hgrid
    obtain ⟨a',ha',hb'⟩ := List.mem_flatMap.mp hgrid
    obtain ⟨b',hb',he⟩ := List.mem_map.mp hb'
    simp only [Prod.mk.injEq] at he
    obtain ⟨h₁,h₂,h₃⟩ := he
    subst a'
    subst b'
    exact ⟨Nat.lt_succ_iff.mp (List.mem_range.mp ha'), Nat.lt_succ_iff.mp (List.mem_range.mp hb'), h₃.symm⟩
  obtain ⟨ha0,hb0,hd⟩ := hinfo
  have hg : F05ThreeBlockCoverPoint K cap u a b d := by
    let X := H - a * M
    let q := X / P
    by_cases hl : b ≤ q
    · let r := q - b
      have hqr : b + r = q := by dsimp only [r]; omega
      have hbase := ends a ha0 q (Or.inl rfl)
      have hbase' : F05ThreeBlockCoverPoint K cap u a (b + r) (X - q * P) := by
        rw [hqr]
        exact hbase
      have ht := f05ThreeBlockCoverPoint_replaceLinear cap u a b r (X - q * P) hN hbase'
      rw [hpcard] at ht
      have hmul : q * P = b * P + r * P := by rw [← Nat.add_mul,hqr]
      have hqP : q * P ≤ X := Nat.div_mul_le_self _ _
      have hdd : d = X - q * P + r * P := by
        change d = X - b * P at hd
        omega
      rwa [hdd]
    · have hceil : f05CeilDiv X P ≤ q + 1 := by
        unfold f05CeilDiv
        split <;> omega
      change b ≤ f05CeilDiv X P at hb0
      have hbc : b = f05CeilDiv X P := by omega
      rw [hd]
      exact ends a ha0 b (Or.inr hbc)
  exact f05ThreeBlockCoverPoint_mono cap u a b d m l p hN ham hbl hdp hg

end PublicationFormalization.H1053
