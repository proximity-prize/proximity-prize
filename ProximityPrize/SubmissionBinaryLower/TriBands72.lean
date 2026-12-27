import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

/-- The numerically distinct charge ranges used at height 128. -/
theorem Band53.ranges128 {z y j c x:ℚ} (band:Band53 128 z y j c x) :
 (y=256∧j≤1∧z=0∧c≤0∧x≤0) ∨ (y=512∧j≤128∧z=0∧c≤0) ∨
 (y=768∧z=128∧j≤161) ∨ (y=1024∧z≤128∧j≤256) ∨
 (y=1280∧z=256∧j≤249) ∨ (y=1536∧z≤256∧j≤316) ∨
 (y=1792∧z=384∧j≤350) ∨ (y=2048∧z≤384∧j≤550∧4*j+z≤2200) ∨
 (2304≤y∧y≤3840∧2*j+1370≤y) ∨
 (4096≤y∧y≤6144∧2*j+1460≤y∧5*j≤2*y+400∧2*j+z≤y+120∧z≤1408) ∨
 (6400≤y∧y≤8192∧2*j+2000≤y∧5*j≤2*y+400) ∨
 (8192≤y∧y≤8448∧5*j≤2*y+400) ∨ 8448≤y:=by
 have low:=(band.envelope128 rfl).1
 have mid:=(band.envelope128 rfl).2.2
 have last (hy:6400≤y) :
    (6400≤y∧y≤8192∧2*j+2000≤y∧5*j≤2*y+400) ∨
    (8192≤y∧y≤8448∧5*j≤2*y+400) ∨ 8448≤y:=by
  rcases le_or_gt 8448 y with a|a
  ·exact .inr (.inr a)
  have pay:5*j≤2*y+400:=by rcases mid with m|m|m <;> linarith only[m,hy,a]
  rcases le_or_gt 8192 y with b|b
  ·exact .inr (.inl ⟨b,a.le,pay⟩)
  rcases band.middle128 rfl with m|m|m
  ·linarith only[hy,m]
  ·linarith only[m,b]
  exact .inl ⟨hy,b.le,m.2,pay⟩
 rcases band.price128 rfl with h|h|h|h|h|h|h|⟨a,b,c⟩|h
 ·rcases band.p128 rfl with t|t|t|t|t|t
  ·exact .inl t
  ·exact .inr (.inl ⟨t.1,low t.1,t.2.2⟩)
  all_goals linarith only[t,h]
 ·right;right;exact .inl h
 ·right;right;right;exact .inl h
 ·right;right;right;right;exact .inl h
 ·right;right;right;right;right;exact .inl h
 ·right;right;right;right;right;right;exact .inl h
 ·right;right;right;right;right;right;right;exact .inl h
 ·right;right;right;right;right;right;right;right
  rcases band.p128 rfl with t|t|t|t|t|t
  ·linarith only[t,a]
  ·linarith only[t,a]
  ·linarith only[t,a]
  ·exact .inl ⟨a,t.2.1,b⟩
  ·have h1:2*j+1460≤y:=by rcases c with u|u <;> linarith only[u,t]
   have h2:5*j≤2*y+400:=by rcases mid with u|u|u <;> linarith only[u,t]
   exact .inr (.inl ⟨t.1,t.2.1,h1,h2,t.2.2⟩)
  exact .inr (.inr (last t))
 ·right;right;right;right;right;right;right;right;right;right
  exact last (by linarith only[h])

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
