import ProximityPrize.SubmissionLower.FixedManyCells19
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset
universe l
variable{Gr:gxo}{L M:List gjB}{V V₀ V₁:giA}{k:ℕ}
def gxp.pair(V₀ V₁ V:giA):Prop:=
 V₀.b0=V.b0∧V₀.u0=V.u0∧V₁.b1=V.b1∧V₁.u1=V.u1 ∧
 (V₀.u1=V.u1∧V₁.u0=V.u0∧V₀.b1+1=V₁.b0 ∨
  V₀.b1=V.b1∧V₁.b0=V.b0∧V₀.u1+1=V₁.u0)
instance:Decidable (gxp.pair V₀ V₁ V):=by unfold gxp.pair;infer_instance
theorem gxp.merge(a:gxp.{l} Gr L V₀)(b:gxp.{l} Gr L V₁)
  (h:gxp.pair V₀ V₁ V):gxp.{l} Gr L V:=by
 refine gxp.join a b ?_
 intro x y hv
 unfold gxp.pair at h
 unfold giA.has at hv ⊢
 omega
theorem gxp.omit(h:L.all (fun A=>
  decide ((Gr.gxC V).b1<(Gr.gxC V).b0∨(Gr.gxC V).u1<(Gr.gxC V).u0 ∨
   335<(Gr.gxC V).b0+A.r∨145<(Gr.gxC V).u0+A.w))=true):
  gxp.{l} Gr L V:=by
 intro A ha hz α I H S b u m B U R W F p hv
 simp only[List.all_eq_true,decide_eq_true_eq] at h
 obtain⟨_,_,_,_⟩:=p.gxC hz hv
 obtain⟨_,_,hh,_⟩:=p.front
 have:=hh.small
 have:=hh.few
 have:=p.hB
 have:=p.hU
 have:=h A ha
 omega
theorem gxD.join(h:gxD.{l} k L)(g:gxD.{l} k M):
  gxD.{l} k (L++M):=by
 intro A ha
 rcases List.mem_append.mp ha with ha|ha
 · exact h A ha
 exact g A ha
theorem gxD.reindex(h:gxD.{l} k L)
  (hs:M.all (fun A=>decide (A∈L))=true):
  gxD.{l} k M:=by
 simp only[List.all_eq_true,decide_eq_true_eq] at hs
 intro A ha
 exact h A (hs A ha)
theorem gxD.gjz{α:Type l}{I D H S:Finset α}
  {b u:α→ℕ}{m:α→ℚ}{see:α→Bool}
  (hl:gxD.{l} 2 L)(h:gi4 I D H S b u m see)
  (wide:Bool)(ha:∃A∈L,A.covers wide D H b u m see):
  gji wide I D H S b u m see:=by
 obtain⟨A,hA,hc⟩:=ha
 exact h.reduce wide hc (hl A hA)
end aaa.aeP
end
