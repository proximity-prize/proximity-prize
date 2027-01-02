import ProximityPrize.SubmissionLower.Arc027
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace aaa.Plane
open abm Polynomial
open scoped Classical
variable{E Φ:Type} [Field E][Field Φ]{δ:Derivation ℤ Φ Φ}
 {h f:Polynomial Φ}{k:ℕ}
theorem a6r(hf:f∈parts h):f.natDegree≤h.natDegree:=
 (Nat.le_mul_of_pos_left _ (agX hf)).trans (size_le hf)
/-- One product excludes all bad labels. The multiplicity of each selected
factor pays for at least k+1 times its degree. -/
theorem a6q(hh:h≠0)(R:Polynomial Φ→E→ Prop)
  (hall:∀f∈parts h,ab0 δ f=0→k<agW h f →
   ∃W:Polynomial E,W≠0∧W.natDegree≤(2130706433+1)*f.natDegree ∧
    ∀z:E,W.eval z≠0→R f z):
  ∃W:Polynomial E,W≠0∧W.natDegree*(k+1)≤(2130706433+1)*h.natDegree ∧
   ∀z:E,W.eval z≠0→ ∀f∈parts h,ab0 δ f=0→k<agW h f→R f z:=by
 have hchoice (f:Polynomial Φ):
   ∃W:Polynomial E,W≠0 ∧
    W.natDegree*(k+1)≤(2130706433+1)*(agW h f*f.natDegree) ∧
    (f∈parts h→ab0 δ f=0→k<agW h f →
     ∀z:E,W.eval z≠0→R f z):=by
  by_cases hs:f∈parts h∧ab0 δ f=0∧k<agW h f
  · obtain⟨hf,hδ,hk⟩:=hs
    obtain⟨W,hn,hd,hw⟩:=hall f hf hδ hk
    refine⟨W,hn,?_,fun _ _ _=>hw⟩
    refine(Nat.mul_le_mul_right (k+1) hd).trans ?_
    rw[Nat.mul_assoc,Nat.mul_comm f.natDegree]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hk)
  exact⟨1,one_ne_zero,by simp,fun hf hδ hk=>(hs ⟨hf,hδ,hk⟩).elim⟩
 choose W hn hd hw using hchoice
 refine⟨∏f∈parts h,W f,Finset.prod_ne_zero_iff.mpr (fun f _=>hn f),?_,?_⟩
 · rw[natDegree_prod _ _ (fun f _=>hn f),Finset.sum_mul,←budget h,Finset.mul_sum]
   exact Finset.sum_le_sum fun f _=>hd f
 intro z hz f hf hδ hk
 rw[eval_prod] at hz
 exact hw f hf hδ hk z (Finset.prod_ne_zero_iff.mp hz f hf)
end aaa.Plane
end
