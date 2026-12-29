import ProximityPrize.SubmissionLower.Debit

set_option autoImplicit false

namespace Aster71.Contact

open Tests

private theorem below_raise {b u a w n m : ℕ} (h : Below b u a w n) (hm : n≤m) :
    Below b u a w m := by
  unfold Below at h ⊢
  exact h.trans_le (Nat.mul_le_mul_left _ hm)

theorem TwinPlan.raiseFloor {b u n m A U : ℕ} (s : TwinPlan b u n A U) (hm : n≤m) :
    TwinPlan b u m A U := by
  refine ⟨s.reduced,below_raise s.tall hm,?_⟩
  intro L hlo hhi
  obtain ⟨a,w,k,e,M,r,p,q,δ,hr,hM,hg,ht,hcap⟩ := s.care L hlo hhi
  refine ⟨a,w,k,e,M,r,p,q,δ,hr,hM,hg,?_,hcap⟩
  rcases ht with ht | ht
  · exact Or.inl (below_raise ht hm)
  · right
    unfold Tight at ht ⊢
    exact ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.trans_le (Nat.mul_le_mul_left _ hm)⟩

theorem JointSeed.raiseFloor {b u n m A U : ℕ} (s : JointSeed b u n A U) (hm : n≤m) :
    JointSeed b u m A U := by
  refine ⟨s.reduced,below_raise s.tall hm,?_⟩
  intro L h hh hlo hhi
  obtain ⟨a,w,l,k,e,M,r,p,q,δ,δ₀,x,o,hr,hM,ha,hw,hl,hs,hx,ht,hd,hb,hg,hp,hc⟩ :=
    (s.care L h hh hlo hhi).witness
  refine ⟨⟨a,w,l,k,e,M,r,p,q,δ,δ₀,x,o,hr,hM,ha,hw,hl,hs,?_,ht,hd,hb,hg,hp,hc⟩⟩
  unfold Swell.Allows at hx ⊢
  exact hx.trans (Nat.mul_le_mul_left _ hm)

end Aster71.Contact

namespace Aster71.Tests

theorem raiseCompactFloor {b u n m A U : ℕ} (hm : n≤m)
    (s : Compact b u n A U ∨ (0<A ∧ 0<U ∧ Contact.JointSeed b u n A U)) :
    Compact b u m A U ∨ (0<A ∧ 0<U ∧ Contact.JointSeed b u m A U) := by
  unfold Compact at s ⊢
  rcases s with ⟨ha,hu,h⟩ | ⟨ha,hu,h⟩
  · exact Or.inl ⟨ha,hu,h.raiseFloor hm⟩
  · exact Or.inr ⟨ha,hu,h.raiseFloor hm⟩

end Aster71.Tests


namespace Aster71.Tests

theorem SeedSupply.raiseFloor {b u n m A U : ℕ} (s : SeedSupply b u n A U) (hm : n≤m) :
    SeedSupply b u m A U := by
  intro k _ _ E _ _ _ _ _ fam ρ H R D S hb hu src fit τ rich
  exact s hb hu src fit τ ⟨rich.toAtom,rich.full,hm.trans_lt rich.large⟩

theorem raiseSuppliedFloor {b u n m A U : ℕ} (hm : n≤m)
    (s : 0<A ∧ 0<U ∧ SeedSupply b u n A U) :
    0<A ∧ 0<U ∧ SeedSupply b u m A U :=
  ⟨s.1,s.2.1,SeedSupply.raiseFloor s.2.2 hm⟩

end Aster71.Tests

