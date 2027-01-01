import ProximityPrize.SubmissionLower.FixedManyCells19
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Layers
open Tests Finset
universe l
variable{Gr:RearGrid19}{L M:List Anchor19}{V V₀ V₁:Extent19}{k:ℕ}
def naa1.pair(V₀ V₁ V:Extent19):Prop:=
 V₀.b0=V.b0∧V₀.u0=V.u0∧V₁.b1=V.b1∧V₁.u1=V.u1 ∧
 (V₀.u1=V.u1∧V₁.u0=V.u0∧V₀.b1+1=V₁.b0 ∨
  V₀.b1=V.b1∧V₁.b0=V.b0∧V₀.u1+1=V₁.u0)
instance:Decidable (naa1.pair V₀ V₁ V):=by unfold naa1.pair;infer_instance
theorem naa1.merge(a:naa1.{l} Gr L V₀)(b:naa1.{l} Gr L V₁)
  (h:naa1.pair V₀ V₁ V):naa1.{l} Gr L V:=by
 refine naa1.join a b ?_
 intro x y hv
 unfold naa1.pair at h
 unfold Extent19.has at hv ⊢
 omega
theorem nag7.join(h:nag7.{l} k L)(g:nag7.{l} k M):
  nag7.{l} k (L++M):=by
 intro A ha
 rcases List.mem_append.mp ha with ha|ha
 · exact h A ha
 exact g A ha
theorem nag7.reindex(h:nag7.{l} k L)
  (hs:M.all (fun A=>decide (A∈L))=true):
  nag7.{l} k M:=by
 simp only[List.all_eq_true,decide_eq_true_eq] at hs
 intro A ha
 exact h A (hs A ha)
theorem nag7.settle{α:Type l}{I D H S:Finset α}
  {b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
  (hl:nag7.{l} 2 L)(h:ShiftMany19 I D H S b u m see)
  (wide:Bool)(ha:∃A∈L,A.covers wide D H b u m see):
  na84 wide I D H S b u m see:=by
 obtain⟨A,hA,hc⟩:=ha
 exact h.reduce wide hc (hl A hA)
end Aster71.Layers
end
