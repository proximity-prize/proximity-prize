import ProximityPrize.SubmissionLower.QuadConjugatePacket
import ProximityPrize.SubmissionLower.RegularPoint
import ProximityPrize.SubmissionLower.Bivariate
import ProximityPrize.SubmissionLower.QuadGreedy

set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 950000

noncomputable section
namespace Aster71.Plane.QuadTaylor
open Finset Polynomial
open scoped Classical
variable{K:Type} [Field K]{ι:Type*}
/-- At common hits the difference of the two messages vanishes. -/
private theorem common_hits{Λ:Finset K}{I:Finset ι}{g:K→ Polynomial K}
  {site:ι→K}(value:ι→K)
  (hinj:Set.InjOn site ↑I)(hg:Set.InjOn g ↑Λ)
  (hdeg:∀z∈Λ,(g z).natDegree≤132162)
  (z:K)(hz:z∈Λ)(w:K)(hw:w∈Λ)(h:z≠w):
  (I.filter fun i=>(g z).eval (site i)=value i ∧
   (g w).eval (site i)=value i).card≤132162:=by
 have hn:g z-g w≠0:=sub_ne_zero.mpr (fun he=>h (hg hz hw he))
 let S:=I.filter fun i=>(g z).eval (site i)=value i∧(g w).eval (site i)=value i
 have hsub:S⊆I:=filter_subset _ _
 have hi:Set.InjOn site ↑S:=hinj.mono fun _ hi=>hsub hi
 change S.card≤_
 rw[←card_image_of_injOn hi]
 apply le_trans _ ((natDegree_sub_le (g z) (g w)).trans (max_le (hdeg z hz) (hdeg w hw)))
 apply Polynomial.card_le_degree_of_subset_roots
 intro t ht
 obtain⟨i,hi,rfl⟩:=mem_image.mp ht
 obtain⟨_,h₁,h₂⟩:=mem_filter.mp hi
 rw[mem_roots hn,IsRoot.def,eval_sub,h₁,h₂,sub_self]

/-- Regular labels on a single fixed pole. The value at the pole is
prescribed by a fractional linear function of the label. Its derivative
is the remaining local coordinate in the bivariate count. -/
theorem regular_card(p:ℕ)[CharP K p](hp:p.Prime)(hp':132162<p)
  (Λ:Finset K)(I:Finset ι)(g:K→ Polynomial K)(site value:ι→K)
  (P Q:Form K)(β a b c d:K)
  (hN:I.card≤262144)
  (hA:∀z∈Λ,178305≤(I.filter fun i=>(g z).eval (site i)=value i).card)
  (hinj:Set.InjOn site ↑I)(hsite:∀i∈I,site i≠β)
  (hg:Set.InjOn g ↑Λ)(hdeg:∀z∈Λ,(g z).natDegree≤132162)
  (hP:P.degreeOf 1≤85∧P.degreeOf 2≤30∧P.degreeOf 3≤359)
  (hQ:Q.degreeOf 1≤85∧Q.degreeOf 2≤30∧Q.degreeOf 3≤359)
  (he:∀z∈Λ,sample z (g z) Q*(g z).derivative.derivative=sample z (g z) P)
  (hβ:∀z∈Λ,(c+d*z)*(g z).eval β=a+b*z)
  (hden:∀z∈Λ,c+d*z≠0)
  (hr:∀z∈Λ,(sample z (g z) Q).eval β≠0):
  Λ.card≤4100000000000000:=by
 let x:=fun z=>(g z).derivative.eval β
 have hfac (j:ℕ) (hj:j≤132162):(j.factorial:K)≠0:=
  RegularPoint.factorial_ne_zero p hp (hj.trans_lt hp')
 have tests:=RegularPoint.point_tests 132162 β Λ I g x site value hinj hsite hfac hdeg
  (fun n _=>regular_packet n Λ g P Q β a b c d hP hQ he hβ hden hr)
 exact greedy_bound Λ I x (fun i z=>(g z).eval (site i)=value i) hN hA
  (common_hits value hinj hg hdeg) tests (@Koala29.Bivariate.bezout K _)

end Aster71.Plane.QuadTaylor
end
