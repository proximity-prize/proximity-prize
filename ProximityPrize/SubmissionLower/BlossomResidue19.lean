import ProximityPrize.SubmissionLower.SproutSmall19
import Mathlib.FieldTheory.Perfect
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.bn6
open MvPolynomial Finset abk.Geometry Projection
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "Base" => MvPolynomial (Fin 3)
variable{E F:Type} [Field E][Field F]{φ:Poly E →+* F}
  {H P G Q:Poly E}{q:Base E}{d:Derivation ℤ E E}{δ:Derivation ℤ F F}
  {M:aeH E J}{m n p w:ℕ}
open bn8
variable{k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]{L:ℕ}
local notation "eX" => algebraMap (Polynomial k) E
variable[CharP k p][CharP E p][Fact (Nat.Prime p)][PerfectField k]
theorem abL(hp:0<p)(hd:afS k d)(f:Polynomial k)
  (hf:f.natDegree≤L)(hs:d (eX f)=0):
  ∃g:Polynomial k,g.natDegree≤L/p∧(eX g)^p=eX f:=by
 rw[hd] at hs
 have hh:Polynomial.derivative f=0:=
  (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial k) E)).mp hs
 obtain⟨g,hg⟩:=Polynomial.map_surjective (frobenius k p)
  (surjective_frobenius k p) (Polynomial.contract p f)
 have he:g^p=f:=by
  rw[←Polynomial.map_frobenius_expand,Polynomial.map_expand,hg,Polynomial.expand_contract p hh hp.ne']
 refine⟨g,?_,by rw[←map_pow,he]⟩
 rw[←he,Polynomial.natDegree_pow,mul_comm] at hf
 exact(Nat.le_div_iff_mul_le hp).mpr hf
theorem bpj(p:ℕ)[CharP E p](hq:∀i,pderiv i P=0)
  {a:J →₀ ℕ}(ha:a∈P.support):
  ∃b:J →₀ ℕ,p•b=a:=by
 have h (i:J):p∣a i:=by
  by_cases hz:a i=0
  · rw[hz];exact dvd_zero _
  have hw:Finsupp.single i 1≤a:=Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hz)
  have he:=coeff_pderiv (i:=i) P (a-Finsupp.single i 1)
  rw[hq,AddMonoidAlgebra.coeff_zero,tsub_add_cancel_of_le hw] at he
  have hz':=(mul_eq_zero.mp he.symm).resolve_left (mem_support_iff.mp ha)
  rw[←Nat.cast_add_one,←CharP.cast_eq_zero_iff E p] at *
  simpa[Finsupp.tsub_apply,Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)] using hz'
 choose b hb using h
 refine⟨Finsupp.equivFunOnFinite.symm b,?_⟩
 ext i
 simpa[Finsupp.smul_apply,smul_eq_mul] using (hb i).symm
theorem bpi(hp:0<p){b:J →₀ ℕ}{a:E}
  {t:J→ℕ}(hw:Finsupp.weight t (p•b)≤w):
  abo t (w/p) (monomial b a):=by
 intro i hi
 obtain rfl:=mem_singleton.mp (support_monomial_subset hi)
 rw[map_nsmul,smul_eq_mul,mul_comm] at hw
 exact(Nat.le_div_iff_mul_le hp).mpr hw
theorem roots(hp:0<p)(hd:afS k d)
  (hc:bov P n w)(hb:ayJ k L P)(hq:∀i,pderiv i P=0)
  (hs:shift d P=0):
  ∃G,G^p=P∧bov G (n/p) (w/p)∧ayJ k (L/p) G:=by
 suffices ∀S:Finset (J →₀ ℕ),S⊆P.support →
   ∃G,G^p= ∑i∈S,monomial i (P.coeff i) ∧
    bov G (n/p) (w/p)∧ayJ k (L/p) G by
  obtain⟨G,he,hc',hb'⟩:=this _ (Subset.rfl)
  exact⟨G,he.trans (as_sum P).symm,hc',hb'⟩
 intro S
 induction S using Finset.induction_on with
 | empty=>exact fun _=>⟨0,by rw[zero_pow hp.ne',sum_empty],
   ⟨abo.zero,abo.zero⟩,ayJ.zero⟩
 | @insert a S ha ih=>
  intro hi
  obtain⟨G,hg,hg',hg''⟩:=ih (fun _ he=>hi (mem_insert_of_mem he))
  have h₀:=hi (mem_insert_self a S)
  obtain⟨b,rfl⟩:=bpj p hq h₀
  obtain⟨f,hf,hh⟩:=hb (p•b)
  have hu:d (eX f)=0:=by
   rw[hh,←shift_coeff,hs,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  obtain⟨g,hg₀,he⟩:=abL hp hd f hf hu
  refine⟨monomial b (eX g)+G,?_,⟨(bpi hp (hc.1 _ h₀)).add hg'.1,
   (bpi hp (hc.2 _ h₀)).add hg'.2⟩,ayJ.add ?_ hg''⟩
  · rw[←frobenius_def,map_add,frobenius_def,frobenius_def,monomial_pow,he,hh,
     hg,sum_insert ha]
  · intro i
    rw[coeff_monomial]
    split
    · exact⟨g,hg₀,rfl⟩
    exact⟨0,by simp,map_zero _⟩
end aaa.bn6
end
