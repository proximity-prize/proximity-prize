import ProximityPrize.SubmissionLower.QuadTensorTin
import ProximityPrize.SubmissionLower.QuadTensorPlait
import ProximityPrize.SubmissionLower.QuadTensorRock
import ProximityPrize.SubmissionLower.QuadTensorPair
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import ProximityPrize.SubmissionLower.QuadLoomFiveEarnings
import ProximityPrize.SubmissionLower.QuadJetAltitude
import ProximityPrize.SubmissionLower.QuadLoomFlowJump
import ProximityPrize.SubmissionLower.QuadLensFirm
import ProximityPrize.SubmissionLower.QuadLensWedge
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Plane.Cramer.Sieve.River
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module
open scoped Classical
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open QuadTaylor.Singular.Fine.Arrow (Firm)
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {P Q : Four k} {μ : κ → ℕ} {m : ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
private theorem feeIron6 (u:ℕ) (hu:u≤7) :
    toll 217 72 12235 (276-u) + toll 115 72 12235 (72-u) ≤
      (toll 115 72 12235 (174-u) + toll 217 72 12235 (174-u)) + toll 217 72 12235 (72-u) + 58278427867 * Tensor.ridge 15 u + 95225618788912 := by
  interval_cases u <;> decide +kernel

theorem endIron6 (h : Firm Γ g S T I site value P Q)
    (hd : 6=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    {β H : Four k} (hp : Pure Q β H 132162 5)
    (hs : Supply P Q (mesh I site 102 * mesh I site 72) 5 12211 132162 m)
    (hc : (∑ i∈I,Tensor.ridge 15 (μ i)) + 11894580 ≤
      2643240 + 15*altitude 132162 (law P Q) + 3*m) : False := by
  have ht : Chart Γ g S T P Q 5 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  obtain ⟨ha,_⟩ := h.sieve_data hd hm
  have hu := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hm i).1)).2
  have hh := (resultant_altitude h.live hd 132162).2
  have ht₀ : 178305≤I.card := by
    have he:=h.large
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  have hx:=hs.pureCurrent (D:=121) (B:=73) (J:=25) (L:=12236)
    (R:=132162*121+altitude 132162 (law P Q)+I.card*72)
    ht hp h.reduced h.live ha Dp Dp (by omega) Dp Dp
    (h.mixed_cuts hd _ _ _ Dp)
  have hx':=ha.river (p:=102) ⟨by decide,by decide,by decide,by decide,by decide⟩
    (h.mixed_cuts hd _ _ _ Dp) h.hits 72 102 ht₀ hx (le_refl _)
  have hsum := Finset.sum_le_sum (s:=I) (fun i hi => feeIron6 (μ i) (hu i hi))
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    ←Finset.mul_sum] at hsum
  change altitude 132162 (law P Q)*874363024640 + 8403923991893252928 +
    (102*I.card+12837960)*73068332623 + I.card*306515083130325 +
    (∑ i∈I, (toll 115 72 12235 (174-μ i) + toll 217 72 12235 (174-μ i))) + 1175*(m*149132944) + I.card*17003749878288 + (∑ i∈I, toll 217 72 12235 (72-μ i)) ≤
    9526547624164267860 + I.card*92894244471657 + 102*I.card*88524463819 +
    I.card*117968905570707 + (∑ i∈I, toll 217 72 12235 (276-μ i)) + I.card*17186737252806 + (∑ i∈I, toll 115 72 12235 (72-μ i)) +
    186606625 * (15991602+altitude 132162 (law P Q)+I.card*72+1-12837960) at hx'
  have := h.size
  omega

end Aster71.Plane.Cramer.Sieve.River
end
noncomputable section
namespace Aster71.Plane.Cramer.Sieve.Gulf
set_option backward.isDefEq.respectTransparency false
section
open MvPolynomial Finset Module
open scoped Classical
variable {k U : Type} [Field k] [CommRing U]
variable {e d s i n m L : ℕ}
open QuadTaylor.Euler.Simple (Four)
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
abbrev Pad (k : Type) (L : ℕ) := Fin (L+1) → Fin (L+1) → k

def stamp (u : Pad k L) : Salt k := ∑ a,∑ b,C (u a b)*«X» 0^a.val*«X» 1^b.val

theorem stamp_zero (u : Pad k L) (h : algebraMap (Salt k) (Frozen k) (stamp u)=0) :
    u=0 := by
  have hi:= IsFractionRing.injective (Salt k) (Frozen k)
  have hh := hi (h.trans (map_zero _).symm)
  funext a b
  let f (i j : Fin (L+1)) : Fin 2 →₀ ℕ := Finsupp.single 0 i.val+Finsupp.single 1 j.val
  have eq (i j : Fin (L+1)) : f i j=f a b ↔ i=a ∧ j=b := by
    refine ⟨fun e=>⟨Fin.ext ?_,Fin.ext ?_⟩,by rintro ⟨rfl,rfl⟩;rfl⟩
    · simpa [f] using DFunLike.congr_fun e 0
    · simpa [f] using DFunLike.congr_fun e 1
  have hz := congrArg (fun H : Salt k => H.coeff (f a b)) hh
  simp only [stamp,coeff_sum,X_pow_eq_monomial,C_mul_monomial,monomial_mul_monomial,
    mul_one,coeff_monomial,
    MvPolynomial.coeff_zero] at hz
  change (∑ i,∑ j,if f i j=f a b then u i j else 0)=0 at hz
  simpa [eq,ite_and] using hz

def sign (u : Pad k L) : Four k := ∑ a,∑ b,C (u a b)*«X» 2^a.val*«X» 3^b.val

theorem polar_sign (u : Pad k L) : polar k (sign u) =
    pc (pc (algebraMap (Salt k) (Frozen k) (stamp u))) := by
  simp [polar,sign,stamp,incl,map_sum]

theorem sign_limit (v : Fin 4) (u : Pad k L) :
    degreeOf v (sign u) ≤ if v=2 ∨ v=3 then L else 0 := by
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun a _ =>
    (degreeOf_sum_le ..).trans (Finset.sup_le fun b _ => ?_))
  refine (degreeOf_mul_le ..).trans ((Nat.add_le_add
    ((degreeOf_mul_le ..).trans (Nat.add_le_add le_rfl (degreeOf_pow_le ..)))
    (degreeOf_pow_le ..)).trans ?_)
  fin_cases v <;> simp [degreeOf_X] <;> omega

end
section
open Polynomial Finset
open scoped Classical
variable {K S U : Type} [Field K] [CommRing S] [CommRing U]
variable {e d s i n m L : ℕ}
section
variable {B A F : S[X]}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem low_split [Nontrivial S] (hb : B.natDegree=e) (hu : IsUnit B.leadingCoeff)
    (ha : A.natDegree≤d) (hf : F.degree < ↑(e+d))
    (hm : F ∈ Ideal.span ({B,A} : Set S[X])) :
    ∃ (p r : S[X]),p.degree < ↑e ∧ r.degree < ↑d ∧ B*r + A*p=F := by
  obtain ⟨r₀,p₀,he⟩:=Ideal.mem_span_pair.mp hm
  obtain ⟨z,hz⟩:=isUnit_iff_exists_inv.mp hu
  have hg : (B*C z).Monic := monic_mul_C_of_leadingCoeff_mul_eq_one hz
  let p:=p₀ %ₘ (B*C z)
  let r:=r₀+A*C z*(p₀ /ₘ (B*C z))
  have hp : p.degree<↑e := (degree_modByMonic_lt p₀ hg).trans_le
    (degree_le_of_natDegree_le ((natDegree_mul_C_le _ _).trans hb.le))
  have h₀ : B*r+A*p=F := by
    rw [← he]
    calc
      _ = r₀ * B + A*(p + B*C z*(p₀ /ₘ (B*C z))) := by unfold r; ring
      _ = _ := by rw [show p + B*C z*(p₀ /ₘ (B*C z))=p₀ from modByMonic_add_div ..,mul_comm A]
  refine ⟨p,r,hp,?_,h₀⟩
  have hx : (A*p).degree < ↑(e+d) := by
    by_cases hA : A=0
    · simp [hA]
    rw [add_comm,Nat.cast_add]
    exact (degree_mul_le ..).trans_lt (WithBot.add_lt_add_of_le_of_lt (by simp [hA])
      (degree_le_of_natDegree_le ha) hp)
  have hr : (B*r).degree < ↑(e+d) := by
    rw [show B*r=F-A*p by rw [← h₀,add_sub_cancel_right]]
    exact (degree_sub_le ..).trans_lt (max_lt hf hx)
  by_cases h : r=0
  · simp [h]
  have hu' : B.leadingCoeff*r.leadingCoeff ≠ 0 := by
    rw [Ne,hu.mul_right_eq_zero]
    exact leadingCoeff_ne_zero.mpr h
  rw [degree_mul' hu',degree_eq_natDegree (leadingCoeff_ne_zero.mp hu.ne_zero),hb,
    degree_eq_natDegree h,Nat.cast_add] at hr
  rw [degree_eq_natDegree h]
  exact_mod_cast (show r.natDegree < d by exact Nat.lt_of_add_lt_add_left (by exact_mod_cast hr : e+r.natDegree<e+d))

theorem low_column [Nontrivial S] (hb : B.natDegree=e) (hu : IsUnit B.leadingCoeff)
    (ha : A.natDegree≤d) (hf : F.degree < ↑(e+d))
    (hm : F ∈ Ideal.span ({B,A} : Set S[X])) :
    ∃ v : Fin (e+d) → S,(sylvester B A e d).mulVec v=fun i=>F.coeff i.val := by
  obtain ⟨p,r,hp,hr,h⟩:=low_split hb hu ha hf hm
  let «Y» : (degreeLT S e) × (degreeLT S d) :=
    (⟨p,mem_degreeLT.mpr hp⟩,⟨r,mem_degreeLT.mpr hr⟩)
  let b := ((degreeLT.basis S e).prod (degreeLT.basis S d)).reindex finSumFinEquiv
  refine ⟨b.repr «Y»,?_⟩
  have hh:=LinearMap.toMatrix_mulVec_repr b (degreeLT.basis S (e+d))
    (sylvesterMap B A hb.le ha) «Y»
  unfold b at *
  rw [toMatrix_sylvesterMap'] at hh
  rw [hh]
  funext i
  rw [degreeLT.basis_repr]
  exact congrArg (fun g : S[X] => g.coeff i.val) h

end
section
variable {B A : K[X][X]}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem triangular [Nontrivial S] (π : K[X] →+* S) (hb : B.natDegree=e)
    (hu : IsUnit (π B.leadingCoeff)) (ha : A.natDegree≤d)
    (hz : π (resultant B A e d)=0)
    (F : Fin (e+d) → K[X][X])
    (hf : ∀ i, ∀ j : ℕ, i.val<j → (F i).coeff j =0)
    (hm : ∀ i, (F i).map π ∈ Ideal.span ({B.map π,A.map π} : Set S[X])) :
    π (∏ i, (F i).coeff i.val)=0 := by
  have hb' := (natDegree_map_of_leadingCoeff_ne_zero π hu.ne_zero).trans hb
  have hu' : IsUnit (B.map π).leadingCoeff := by
    rwa [leadingCoeff_map_of_leadingCoeff_ne_zero π hu.ne_zero]
  have hi (i : Fin (e+d)) : ((F i).map π).degree < ↑(e+d) := by
    rw [degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_map,hf i _ (i.isLt.trans_le hj),map_zero]
  choose v hv using fun i => low_column hb' hu'
    (natDegree_map_le.trans ha) (hi i) (hm i)
  let W : Matrix (Fin (e+d)) (Fin (e+d)) K[X] := Matrix.of fun j i => (F i).coeff j.val
  have hw : W.IsUpperTriangular := by
    intro j i h
    exact hf i j.val h
  let V : Matrix (Fin (e+d)) (Fin (e+d)) S := Matrix.of fun j i => v i j
  have he : π.mapMatrix W = sylvester (B.map π) (A.map π) e d * V := by
    ext j i
    change π ((F i).coeff j.val) =
      ((sylvester (B.map π) (A.map π) e d).mulVec (v i)) j
    rw [hv]
    exact (coeff_map ..).symm
  rw [show (∏ i, (F i).coeff i.val) = W.det from (Matrix.det_of_isUpperTriangular hw).symm,
    RingHom.map_det,he,Matrix.det_mul,← resultant,resultant_map_map,hz,zero_mul]

end
section
variable {q : K[X]} {B A : K[X][X]} {φ : K[X][X] →+* U}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
section
def tile (φ : K[X][X] →+* U) (i n : ℕ) : Prop :=
  ∃ F : K[X][X],φ F=0 ∧ (∀ j,i<j → F.coeff j=0) ∧ F.coeff i ≠ 0 ∧ (F.coeff i).natDegree=n

def floorAt (φ : K[X][X] →+* U) (i n : ℕ) : Prop :=
  tile φ i n ∧ ∀ u,tile φ i u → n≤u

theorem choose_row (hq : q ≠ 0) (hz : φ (C q)=0) (i : ℕ) :
    ∃ n,floorAt φ i n := by
  have hv : ∃ n,tile φ i n := by
    refine ⟨q.natDegree,C q*«X»^i,by rw [_root_.map_mul,hz,zero_mul],?_,?_,?_⟩
    · exact fun j hj => by rw [coeff_C_mul_X_pow,if_neg (by omega)]
    · simpa [coeff_C_mul_X_pow] using hq
    · simp [coeff_C_mul_X_pow]
  exact ⟨Nat.find hv,Nat.find_spec hv,fun u h=>Nat.find_min' hv h⟩

theorem vanishing_row (hb : B.natDegree=e) (hu : IsCoprime B.leadingCoeff q)
    (hz : φ (C q)=0) (hB : φ B=0) (hi : e ≤ i) (hn : floorAt φ i n) : n=0 := by
  obtain ⟨u,v,he⟩:=hu
  let t:=i-e
  let F := C u*(B*«X»^t)+C (v*q)*«X»^i
  have h (j : ℕ) (hj : i ≤ j) :
      F.coeff j=u*B.coeff (j-t)+(if i=j then v*q else 0) := by
    have hjt : t≤j := (Nat.sub_le ..).trans hj
    unfold F
    rw [coeff_add,coeff_C_mul,coeff_C_mul_X_pow,coeff_mul_X_pow',if_pos hjt]
    simp [eq_comm]
  have hl : F.coeff i=1 := by
    rw [h i le_rfl,if_pos rfl,show i-t=e by unfold t;omega,← hb,coeff_natDegree,he]
  refine Nat.eq_zero_of_le_zero (hn.2 0 ⟨F,?_,?_,by rw [hl];exact one_ne_zero,by simp [hl]⟩)
  · simp only [F,_root_.map_add,_root_.map_mul,hB,hz,mul_zero,zero_mul,zero_add]
  · intro j hj
    rw [h j hj.le,if_neg (by omega),coeff_eq_zero_of_natDegree_lt (by unfold t;omega),mul_zero,zero_add]

end
section
theorem coprime_unit {R : Type} [CommRing R] (π : R →+* S)
    {a b : R} (h : IsCoprime a b) (hz : π b = 0) : IsUnit (π a) := by
  obtain ⟨u,v,h⟩:=h
  refine isUnit_iff_exists_inv'.mpr ⟨π u,?_⟩
  have := congrArg π h
  simpa only [_root_.map_add,_root_.map_mul,hz,mul_zero,add_zero,_root_.map_one] using this

theorem share (π : K[X] →+* S) (hπ : ∀ a,π a=0 ↔ q ∣ a)
    (hb : B.natDegree=e) (hu : IsCoprime B.leadingCoeff q)
    (ha : A.natDegree≤d) (hr : q ∣ resultant B A e d)
    (hm : ∀ F,φ F=0 → F.map π ∈ Ideal.span ({B.map π,A.map π} : Set S[X]))
    (r : Fin (e+d) → ℕ) (ht : ∀ i,tile φ i.val (r i)) :
    q.natDegree ≤ ∑ i,r i := by
  choose F hz hf hg hl using ht
  have hd : q ∣ (∏ i, (F i).coeff i.val) := by
    rw [← hπ]
    cases subsingleton_or_nontrivial S with
    | inl hs => exact Subsingleton.elim .. 
    | inr hn =>
      exact triangular π hb (coprime_unit π hu ((hπ q).mpr dvd_rfl)) ha
        ((hπ _).mpr hr) F hf (fun i=>hm _ (hz i))
  have hh : (∏ i, (F i).coeff i.val) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _=>hg i)
  have hx:=natDegree_le_of_dvd hd hh
  rw [natDegree_prod _ _ (fun i _ => hg i)] at hx
  simpa only [hl] using hx

end
end
section
variable {φ : K[X][X] →+* U} {r : Fin s → ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
def pile (v : Fin s → S) : S[X] := ∑ i,C (v i)*«X»^i.val

theorem pile_row (v : Fin s → S) (j : Fin s) : (pile v).coeff j.val=v j := by
  rw [pile,finsetSum_coeff,Fintype.sum_eq_single j]
  · rw [coeff_C_mul_X_pow,if_pos rfl]
  intro i hi
  rw [coeff_C_mul_X_pow,if_neg (fun h=>hi (Fin.ext h.symm))]

theorem pile_low (v : Fin s → S) : (pile v).degree < ↑s := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  rw [pile,finsetSum_coeff]
  exact sum_eq_zero fun i _=>by rw [coeff_C_mul_X_pow,if_neg (by omega)]

theorem pile_free (hr : ∀ i,floorAt φ i.val (r i))
    (v : ∀ i,Fin (r i) → K) (h : φ (pile fun i => pile (v i))=0) : v=0 := by
  let F := pile fun i=>pile (v i)
  have hF : F=0 := by
    by_contra hf
    let i : Fin s := ⟨F.natDegree,(natDegree_lt_iff_degree_lt hf).mpr (pile_low _)⟩
    have hn : F.coeff i.val≠0 := by
      rw [show i.val=F.natDegree from rfl,coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hf
    have ht : tile φ i.val (F.coeff i.val).natDegree :=
      ⟨F,h,fun j hj=>coeff_eq_zero_of_natDegree_lt hj,hn,rfl⟩
    have hm := (hr i).2 _ ht
    apply (not_lt_of_ge hm)
    rw [natDegree_lt_iff_degree_lt hn]
    unfold F
    rw [pile_row]
    exact pile_low _
  funext i j
  have hh : pile (v i) = 0 := by
    rw [← pile_row (fun i=>pile (v i)) i,show pile (fun i=>pile (v i))=0 from hF,coeff_zero]
  change v i j=0
  rw [← pile_row (v i) j,hh,coeff_zero]

theorem pile_shrink (hr : ∀ i,floorAt φ i.val (r i))
    (c : Fin s → ℕ) (hc : ∀ i,c i ≤ r i)
    (v : ∀ i,Fin (c i) → K) (h : φ (pile fun i => pile (v i))=0) : v=0 := by
  let w (i : Fin s) (j : Fin (r i)):=if hj : j.val<c i then v i ⟨j,hj⟩ else 0
  have he (i : Fin s) : pile (v i)=pile (w i) := by
    ext j
    by_cases hj : j<c i
    · rw [show (pile (v i)).coeff j=v i ⟨j,hj⟩ from pile_row _ ⟨j,hj⟩,
          show (pile (w i)).coeff j=w i ⟨j,hj.trans_le (hc i)⟩ from pile_row _ ⟨j,_⟩]
      simp [w,hj]
    rw [(degree_lt_iff_coeff_zero ..).mp (pile_low (v i)) _ (le_of_not_gt hj)]
    by_cases hu : j<r i
    · rw [show (pile (w i)).coeff j=w i ⟨j,hu⟩ from pile_row _ ⟨j,hu⟩]
      simp [w,hj]
    exact ((degree_lt_iff_coeff_zero ..).mp (pile_low _) _ (le_of_not_gt hu)).symm
  simp_rw [he] at h
  have hw:=pile_free hr w h
  funext i j
  have := congrFun (congrFun hw i) (Fin.castLE (hc i) j)
  simpa [w,j.isLt] using this

end
section
variable {q : K[X]} {B A : K[X][X]}
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
theorem residue_aux (π : K[X] →+* S) (hπ : ∀ a,π a=0 ↔ q ∣ a)
    (hq : q≠0) (hb : B.natDegree=e) (hu : IsCoprime B.leadingCoeff q)
    (ha : A.natDegree≤d) (hr : q ∣ resultant B A e d) :
    ∃ (U : Type) (_ : CommRing U) (φ : K[X][X] →+* U),
      φ (C q)=0 ∧ φ B=0 ∧ φ A=0 ∧
      ∃ r : Fin (e+d) → ℕ, (∀ i,floorAt φ i.val (r i)) ∧
        q.natDegree ≤ ∑ i,r i ∧ ∀ i,e ≤ i.val → r i=0 := by
  let H := Ideal.span ({B.map π,A.map π} : Set S[X])
  let φ := (Ideal.Quotient.mk H).comp (mapRingHom π)
  have hm (F : K[X][X]) : φ F=0 ↔ F.map π ∈ H := Ideal.Quotient.eq_zero_iff_mem
  have hz : φ (C q) = 0 := by
    rw [hm,map_C,(hπ _).mpr dvd_rfl,_root_.map_zero]
    exact H.zero_mem
  have hB : φ B=0 := (hm _).mpr (Ideal.subset_span (by simp))
  have hA : φ A=0 := (hm _).mpr (Ideal.subset_span (by simp))
  choose r ht using fun i : Fin (e+d) => choose_row hq hz i.val
  exact ⟨_,inferInstance,φ,hz,hB,hA,r,ht,
    share π hπ hb hu ha hr (fun F=>(hm F).mp) r (fun i=>(ht i).1),
    fun i hi=>vanishing_row hb hu hz hB hi (ht i)⟩

theorem residue (hq : q≠0) (hb : B.natDegree=e) (hu : IsCoprime B.leadingCoeff q)
    (ha : A.natDegree≤d) (hr : q ∣ resultant B A e d) :
    ∃ (U : Type) (_ : CommRing U) (φ : K[X][X] →+* U),
      φ (C q)=0 ∧ φ B=0 ∧ φ A=0 ∧
      ∃ r : Fin (e+d) → ℕ, (∀ i,floorAt φ i.val (r i)) ∧
        q.natDegree ≤ ∑ i,r i ∧ ∀ i,e ≤ i.val → r i=0 := by
  let J := Ideal.span ({q} : Set K[X])
  let π : K[X] →+* (K[X] ⧸ J) := Ideal.Quotient.mk J
  have hπ (a : K[X]) : π a=0 ↔ q ∣ a := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  exact residue_aux π hπ hq hb hu ha hr

theorem truncate (r : Fin s → ℕ) (h : n ≤ ∑ i,r i) (m : ℕ) :
    min n m ≤ ∑ i,min (r i) m := by
  by_cases hx : ∀ i,r i≤m
  · simpa only [fun i => min_eq_left (hx i)] using
      (min_le_left n m).trans h
  push Not at hx
  obtain ⟨i,hi⟩:=hx
  have h' := Finset.single_le_sum (f:=fun j=>min (r j) m)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [min_eq_right hi.le] at h'
  exact (min_le_right n m).trans h'

theorem derivative_unit (φ : K[X][X] →+* U) (hz : φ (C q)=0)
    (he : e ≠ 0) (hb : B.natDegree=e) (hB : φ B=0)
    (hk : IsCoprime (resultant B B.derivative e (e-1)) q) :
    IsUnit (φ B.derivative) := by
  obtain ⟨a,b,_,_,h⟩:=exists_mul_add_mul_eq_C_resultant B B.derivative hb.le
    ((natDegree_derivative_le B).trans (by rw [hb] : B.natDegree-1≤e-1)) (.inl he)
  have hh : IsUnit (φ (C (resultant B B.derivative e (e-1)))) :=
    coprime_unit (φ.comp C) hk hz
  rw [← h,_root_.map_add,_root_.map_mul,_root_.map_mul,hB,zero_mul,zero_add] at hh
  exact isUnit_of_mul_isUnit_left hh

end
end
section
open MvPolynomial Finset Module
open scoped Classical
variable {k U : Type} [Field k] [CommRing U]
variable {e d s i n m L : ℕ}
open QuadTaylor.Euler.Simple (Four)
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
section
abbrev Paper (k : Type) (c : Fin s → ℕ) (L : ℕ) :=
  ∀ i,Fin (c i) → Pad k L

variable (k) in
def draw (c : Fin s → ℕ) (L : ℕ) : Paper k c L →ₗ[k] Four k where
  toFun u := ∑ i,(∑ t,sign (u i t)*«X» 0^t.val)*«X» 1^i.val
  map_add' u v := by
    simp [sign,add_mul,sum_add_distrib]
  map_smul' a v := by
    simp [sign,smul_eq_C_mul,smul_eq_mul,Finset.mul_sum,← mul_assoc]

variable {c : Fin s → ℕ}

theorem draw_limit (hm : ∀ i,c i≤m) (he : ∀ i,e ≤ i.val → c i=0)
    (v : Fin 4) (u : Paper k c L) :
    degreeOf v (draw k c L u) ≤ if v=0 then m else if v=1 then e else L := by
  change degreeOf v (∑ i,(∑ t,sign (u i t)*«X» 0^t.val)*«X» 1^i.val) ≤ _
  simp_rw [Finset.sum_mul]
  refine (degreeOf_sum_le ..).trans (Finset.sup_le fun i _ =>
    (degreeOf_sum_le ..).trans (Finset.sup_le fun t _ => ?_))
  have hi : i.val<e := by
    by_contra! h
    exact (Nat.ne_of_gt (Nat.zero_lt_of_lt t.isLt)) (he i h)
  have ht := hm i
  refine (degreeOf_mul_le ..).trans ((Nat.add_le_add
    ((degreeOf_mul_le ..).trans (Nat.add_le_add (sign_limit ..) (degreeOf_pow_le ..)))
    (degreeOf_pow_le ..)).trans ?_)
  fin_cases v <;> simp [degreeOf_X] <;> omega

theorem polar_draw (u : Paper k c L) : polar k (draw k c L u) =
    pile fun i => pile fun t => algebraMap (Salt k) (Frozen k) (stamp (u i t)) := by
  change polar k (∑ i,(∑ t,sign (u i t)*«X» 0^t.val)*«X» 1^i.val) = _
  have hx : polar k («X» 0)=pc px := by simp [polar]
  have hy : polar k («X» 1)=px := by simp [polar]
  simp only [pile,map_sum,map_mul,map_pow,polar_sign,hx,hy]

theorem paper_rank (c : Fin s → ℕ) :
    finrank k (Paper k c L)=(∑ i,c i)*(L+1)^2 := by
  rw [finrank_pi_fintype k (M:=fun i=> Fin (c i) → Pad k L)]
  simp [Pad,Module.finrank_pi_fintype,Finset.sum_mul,pow_two,mul_assoc]

theorem section_of_rows {φ : Polynomial (Polynomial (Frozen k)) →+* U} {r : Fin s → ℕ}
    (hr : ∀ i,floorAt φ i.val (r i)) (hc : ∀ i,c i ≤ r i)
    (hm : ∀ i,c i≤m) (he : ∀ i,e ≤ i.val → c i=0) :
    River.Section (φ.comp (polar k)) (draw k c L) e L m := by
  refine ⟨?_,fun u=>by simpa using draw_limit hm he 0 u,
    fun u=>by simpa using draw_limit hm he 1 u,
    fun u=>by simpa using draw_limit hm he 2 u,
    fun u=>by simpa using draw_limit hm he 3 u⟩
  intro u hu
  rw [RingHom.comp_apply,polar_draw] at hu
  have hh:=pile_shrink hr c hc _ hu
  funext i t
  exact stamp_zero _ (congrFun (congrFun hh i) t)

end
section
theorem polar_base (X₀ : Polynomial k) :
    polar k (Aster71.Plane.Cramer.base k X₀) = pc (X₀.map (Aster71.Plane.Cramer.incl k)) := by
  have hh : (polar k).comp (Aster71.Plane.Cramer.base k) = Polynomial.C.comp (Polynomial.mapRingHom (Aster71.Plane.Cramer.incl k)) := by
    apply Polynomial.ringHom_ext
    · intro a; simp [polar,Aster71.Plane.Cramer.base]
    simp [polar,Aster71.Plane.Cramer.base]
  exact DFunLike.congr_fun hh X₀

theorem polar_derivative (Q : Four k) :
    polar k (pderiv 1 Q) = (polar k Q).derivative := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [polar]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    rw [pderiv_mul,map_add,map_mul,map_mul,map_mul,hp,Polynomial.derivative_mul]
    fin_cases i <;> simp [polar,pderiv_X]

variable {P Q : Four k} {B : Polynomial (Polynomial (Frozen k))} {q u : Polynomial (Frozen k)} {X₀ : Polynomial k}

theorem grant (hq : q≠0) (he : e≠0) (hb : B.natDegree=e)
    (hf : polar k Q=pc u * B)
    (ha : (polar k P).natDegree≤d) (hr : q ∣ B.resultant (polar k P) e d)
    (hu : IsCoprime B.leadingCoeff q)
    (hk : IsCoprime (B.resultant B.derivative e (e-1)) q)
    (hw : IsCoprime u q) (hx : IsCoprime (X₀.map (Aster71.Plane.Cramer.incl k)) q)
    (L N : ℕ) :
    River.Supply P Q X₀ e L N (min q.natDegree (2*N)) := by
  obtain ⟨«Z»,hi,φ,hz,hB,hA,r,ht,hr',hy⟩:=residue hq hb hu ha hr
  let c := fun i => min (r i) (2*N)
  refine ⟨«Z»,hi,φ.comp (polar k),hA,?_,?_,?_,Paper k c L,inferInstance,inferInstance,
    inferInstance,?_,draw k c L,?_⟩
  · rw [RingHom.comp_apply,hf,map_mul,hB,mul_zero]
  · rw [RingHom.comp_apply,polar_derivative,hf,Polynomial.derivative_C_mul,map_mul]
    exact (coprime_unit (φ.comp pc) hw hz).mul (derivative_unit φ hz he hb hB hk)
  · rw [RingHom.comp_apply,polar_base]
    exact coprime_unit (φ.comp pc) hx hz
  · rw [paper_rank]
    exact Nat.mul_le_mul_right _ (truncate r hr' _)
  · exact section_of_rows ht (fun _ => min_le_left ..) (fun _ => min_le_right ..)
      (fun i h=>by simp [c,hy i h])

end
end
end Aster71.Plane.Cramer.Sieve.Gulf
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Freeze
open MvPolynomial (degreeOf)
open scoped Classical
open Cramer Cramer.Sieve Cramer.Sieve.River
variable {k : Type} [Field k] [CharP k 2130706433] [Infinite k]
variable {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {A B β H : Form k} {e : ℕ}
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
theorem Firm.no_iron (h : Firm Γ g S T I site value A B)
    (hd : e+1=max (degreeOf 1 A) (degreeOf 1 B+1)) (he : 4≤e) (hu : e≤6)
    (hp : Pure B β H 132162 e)
    (hn : IsRelPrime (polar k H) (Tensor.angular k A B e))
    (hk : IsRelPrime (polar k H) (polar k H).derivative) : False := by
  obtain ⟨P₀,hP⟩ := Tensor.untagged_plane hp.left hp.right
  have hdeg : (Tensor.fixedPlane k P₀).natDegree=e := by rw [← hP,polar_natDegree,hp.deg]
  have ha : (polar k A).natDegree≤e+1 := by rw [polar_natDegree];omega
  let U := (polar k β).coeff 0
  have hB : polar k B=C U*Tensor.fixedPlane k P₀ := by
    rw [hp.fact,map_mul,←hP,eq_C_of_natDegree_eq_zero
      (show (polar k β).natDegree=0 by rw [polar_natDegree,hp.zero])]
  have hF : U≠0 := by
    have hv := (map_ne_zero_iff _ (polar_injective k)).mpr h.live
    rw [hB] at hv
    exact fun h => hv (by rw [h,map_zero,zero_mul])
  rw [hP] at hn hk
  obtain ⟨μ,hμ⟩ := tube_powers site value (law_ne (A:=A) h.live)
  have hb := (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites
    (fun i _ => (hμ i).1)).2
  let X₀ := if e=4 then mesh I site 224 * mesh I site 81 else if e=5 then mesh I site 102 * mesh I site 72 else mesh I site 193 * mesh I site 61
  have hx : X₀≠0 := by
    unfold X₀
    split_ifs <;> exact mul_ne_zero (mesh_ne _ _ _) (mesh_ne _ _ _)
  obtain ⟨q,hq,hq',h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
    Tensor.protected_iron (by omega : 2≤e) (Tensor.small_degree (by omega) (by omega)) hdeg ha
      h.num.2.1 h.den.2.1 hB hn (polar_prime h.reduced) hk hx hF h.sites
      (h.size.trans Dp) (resultant_altitude h.live hd 132162).2 hb (fun i _ => (hμ i).1)
  have hh := Gulf.grant hq (by omega : e≠0) hdeg hB ha hq' h₁ h₂ h₃ h₄
  dsimp only [X₀] at hh
  interval_cases e
  · exact endIron5 h hd hμ hp (hh 14678 132162) (h₅ rfl rfl)
  · exact endIron6 h hd hμ hp (hh 12211 132162) (h₆ Dp)
  exact end7 h hd hμ (hh 10510 132162) (h₆ Dp)

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)

private theorem part (i:Fin 4) {F:Poly k} {u:Fin 4→₀ℕ}
    (h:u∈(pderiv i F).support) : u+Finsupp.single i 1∈F.support := by
  by_contra hn
  apply mem_support_iff.mp h
  simp [coeff_pderiv,notMem_support_iff.mp hn]

theorem factor_third (hn:F≠0) (hh:weightedTotalDegree heat F≤3)
    (hg:weightedTotalDegree heat G=2) (h:F=G*Q) :
    δ (δ (δ F)) * η G = 3 * δ (η F) * δ (δ G) := by
  subst F
  rw [weight_mul _ (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),hg] at hh
  have h₀:η Q=0 := by
    apply MvPolynomial.ext
    intro i
    simp
    apply notMem_support_iff.mp
    intro hm
    have hx:=le_weightedTotalDegree heat (part 2 hm)
    simp [heat_eq,Finsupp.single_apply] at hx
    omega
  have h₁:δ (δ Q)=0 := by
    apply MvPolynomial.ext
    intro i
    simp
    apply notMem_support_iff.mp
    intro hm
    have hx:=le_weightedTotalDegree heat (part 1 (part 1 hm))
    simp [heat_eq,Finsupp.single_apply] at hx
    omega
  have h₂:δ (η G)=0 := by
    apply MvPolynomial.ext
    intro i
    simp
    apply notMem_support_iff.mp
    intro hm
    have hx:=le_weightedTotalDegree heat (part 2 (part 1 hm))
    simp [heat_eq,Finsupp.single_apply] at hx
    omega
  have h₃:δ (δ (δ G))=0 := by
    apply MvPolynomial.ext
    intro i
    simp
    apply notMem_support_iff.mp
    intro hm
    have hx:=le_weightedTotalDegree heat (part 1 (part 1 (part 1 hm)))
    simp [heat_eq,Finsupp.single_apply] at hx
    omega
  simp only [pderiv_mul,map_add,h₀,h₁,h₂,h₃,map_zero]
  ring

variable {A B : Four k}
def slab (B D:Four k) := em D * MvPolynomial.X 1^2 + em B*MvPolynomial.X 1
def axis (A K:Four k) := wr 2 A K

theorem parts (hs:Surface F) (hd:Fixed D) (hb:Fixed B) (hP:F=P+Q*MvPolynomial.X 2)
    (hQ:η F=Q) (h₁:rate F 1=K*B) (h₂:rate F 2=K*D) :
    F=em K*slab B D + em (rate F 0) ∧
    Q=em (pderiv 2 K)*slab B D + em (pderiv 2 (rate F 0)) := by
  have h:F=em K*slab B D+em (rate F 0) := by
    conv_lhs => rw [hs.rate_eq,h₁,h₂]
    simp only [slab,map_mul]
    ring
  refine ⟨h,?_⟩
  have hv:η (MvPolynomial.X 1:Poly k)=0:=pderiv_X_of_ne Dp
  have hz:η (slab B D)=0 := by
    simp only [slab,pow_two,pderiv_mul,map_add,hv,part_embed (.inl rfl),hd.still (.inl rfl),
      hb.still (.inl rfl)]
    simp
  simpa only [hQ,pderiv_mul,hz,mul_zero,add_zero,map_add,part_embed (.inl rfl)] using
    (congrArg (η) h)

theorem mixed (hk:Pure K) (hP:F=P+Q*MvPolynomial.X 2)
    (h:F=em K*G+em A) (hQ:Q=em (pderiv 2 K)*G+em (pderiv 2 A)) :
    timePart P Q = em (axis A K)*drift G-drift (em (axis A K))*G+
      timePart (em A) (em (pderiv 2 A)) ∧
    speedPart P Q = em (axis A K)*δ G := by
  have h₁:timePart P Q=timePart F Q := by simpa using centered_time hP 1
  have h₂:speedPart P Q=speedPart F Q := by simpa using centered_speed hP 1
  rw [h₁,h₂,h,hQ]
  have ha (R S:Poly k) : drift (R+S)=drift R+drift S := by
    rw [drift,dx_add,map_add,drift,drift]
    ring
  have hx:=pure_embed (pure_part hk)
  simp only [axis,wr,timePart,speedPart,map_sub,map_mul,ha,drift_product,pure_embed hk,hx,
    drift_sub,pderiv_mul,map_add,vv_embed]
  constructor <;> ring

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
variable {A B:Four k}

theorem slab_third (Zeta B D:Four k) :
    δ (δ (δ (em Zeta*drift (slab B D)-drift (em Zeta)*slab B D))) =
      6*em (wr 1 D Zeta) := by
  have h₀:dx (1: Poly k)=0 := by rw [←map_one C,dx_C,Polynomial.derivative_one,map_zero]
  have hv:drift (MvPolynomial.X 1 :Poly k)=0 := by
    have hh:dx (MvPolynomial.X 1 :Poly k)=0 := by simpa [h₀] using dx_mul_X (1:Poly k) 1
    rw [drift,hh,pderiv_X_of_ne (by decide:(1:Fin 4)≠0),mul_zero,add_zero]
  have ha (R S:Poly k) : drift (R+S)=drift R+drift S := by
    rw [drift,dx_add,map_add,drift,drift]
    ring
  simp only [slab,pow_two,ha,drift_product,hv,drift_embed,wr,map_sub,map_mul,map_add,
    pderiv_mul,vv_embed,pderiv_X_self,Derivation.map_one_eq_zero,map_zero,
    mul_zero,zero_mul,zero_add,add_zero,mul_one,one_mul]
  ring

theorem time_third (hk:Pure K) (hP:F=P+Q*MvPolynomial.X 2)
    (h:F=em K*slab B D+em A) (hQ:Q=em (pderiv 2 K)*slab B D+em (pderiv 2 A)) :
    δ (δ (δ (timePart P Q))) =6 * em (wr 1 D (axis A K)) := by
  have h₀:δ (δ (δ (timePart (em A) (em (pderiv 2 A)))))=0 := by
    simp only [timePart,drift_embed,map_sub,map_add,pderiv_mul,vv_embed,pderiv_X_self,
      Derivation.map_one_eq_zero,map_zero,mul_zero,zero_mul,zero_add,add_zero,sub_zero]
  rw [(mixed hk hP h hQ).1,map_add,map_add,map_add,h₀,add_zero,slab_third]

theorem speed_mixed (hk:Pure K) (hP:F=P+Q*MvPolynomial.X 2)
    (h:F=em K*slab B D+em A) (hQ:Q=em (pderiv 2 K)*slab B D+em (pderiv 2 A)) :
    δ (speedPart P Q)=2*em (axis A K)*em D ∧ δ (δ (δ (speedPart P Q)))=0 := by
  have hh:δ (speedPart P Q)=2*em (axis A K)*em D := by
    rw [(mixed hk hP h hQ).2]
    simp only [slab,pow_two,map_add,pderiv_mul,vv_embed,pderiv_X_self,
      Derivation.map_one_eq_zero,map_zero,mul_zero,zero_mul,zero_add,add_zero]
    ring
  have h₂:δ (2:Poly k)=0:=by rw [←map_ofNat C 2,pderiv_C]
  rw [hh,pderiv_mul,pderiv_mul,h₂,vv_embed,vv_embed]
  simp

theorem width_pair (hk:Pure K) (hP:F=P+Q*MvPolynomial.X 2)
    (h:F=em K*slab B D+em A) (hQ:Q=em (pderiv 2 K)*slab B D+em (pderiv 2 A)) :
    Width (timePart P Q) 3 ∧ Width (speedPart P Q) 1 := by
  obtain ⟨h₁,h₂⟩:=mixed hk hP h hQ
  have hx:Width (MvPolynomial.X 1:Poly k) 1:=by simp [Width]
  have hl:Width (slab B D) 2:=by
    rw [slab,pow_two]
    exact ((width_embed D).mul (hx.mul hx)).add
      (((width_embed B).mul hx).trans Dp)
  have ht:Width (timePart (em A) (em (pderiv 2 A))) 3 :=
    (show Width (timePart (em A) (em (pderiv 2 A))) 1 from
      ((width_embed _).mul (width_embed _).along).sub ((width_embed _).mul
         (width_embed _).along)).trans Dp
  rw [h₁,h₂]
  exact ⟨(((width_embed _).mul hl.along).sub ((width_embed _).along.mul hl)).add ht,
    (width_embed _).mul hl.vertical⟩

theorem motion_extract (hp:Low P d b l) (hq:Low Q d b l)
    (hk:Pure K) (hP:F=P+Q*MvPolynomial.X 2)
    (h:F=em K*slab B D+em A) (hQ:Q=em (pderiv 2 K)*slab B D+em (pderiv 2 A)) :
    δ (η (motion P Q))=2*em (axis A K)*em D ∧
    δ (δ (δ (motion P Q))) =6 * em (wr 1 D (axis A K)) := by
  obtain ⟨h₁,h₂⟩:=speed_mixed hk hP h hQ
  constructor
  · rw [motion,map_add,pderiv_mul,pderiv_X_self,(time_low hp hq).deriv,(speed_low hp hq).deriv,
      zero_mul,zero_add,zero_add,mul_one,h₁]
  rw [motion]
  have hn:δ (MvPolynomial.X 2:Poly k)=0:=pderiv_X_of_ne Dp
  simp only [map_add,pderiv_mul,hn,mul_zero,add_zero,zero_mul,h₂,time_third hk hP h hQ]
end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
variable {A B:Four k}

def Balance (D M:Poly k) (G:Poly k) :=
  (M*pderiv 0 D-D*pderiv 0 M)*η G=M*D*δ (δ G)

theorem balance (hs:Surface F) (hd:Fixed D) (hb:Fixed B) (hk:Pure K)
    (h₁:rate F 1=K*B) (h₂:rate F 2=K*D)
    (hp:Low P d b l) (hq:Low Q d b l) (h₀:F=P+Q*MvPolynomial.X 2)
    (hG:weightedTotalDegree heat G=2) (ht:G∣motion P Q) (hn:motion P Q≠0) :
    Balance (em D) (em (axis (rate F 0) K)) G := by
  have hQ:η F=Q := by
    rw [h₀,map_add,pderiv_mul,pderiv_X_self,hp.deriv,hq.deriv,zero_mul,zero_add,zero_add,mul_one]
  obtain ⟨ha,hb'⟩:=parts hs hd hb h₀ hQ h₁ h₂
  obtain ⟨hu,hv⟩:=width_pair hk h₀ ha hb'
  obtain ⟨hL,hR⟩:=motion_extract hp hq hk h₀ ha hb'
  obtain ⟨R,hR'⟩:=ht
  have he:=factor_third hn (heat_bound hp hq hu hv) hG hR'
  rw [hL,hR,wr,map_sub,map_mul,map_mul] at he
  have h₆:(6:k)≠0:= by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 6).mp Dp
  have hn₆:(6:Poly k)≠0 := by
    rw [←map_ofNat C 6,←map_ofNat Polynomial.C 6]
    exact (map_ne_zero_iff C (C_injective _ _)).mpr (Polynomial.C_ne_zero.mpr h₆)
  rw [Balance,vy_embed,vy_embed]
  apply mul_left_cancel₀ hn₆
  linear_combination he

theorem scene_balance (h:Scene Γ g S T I site value F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (hh:weightedTotalDegree heat G=2) (hd:Fixed D) (hb:Fixed B) (hk:Pure K)
    (h₁:rate F 1=K*B) (h₂:rate F 2=K*D) :
    Balance (em D) (em (axis (rate F 0) K)) G := by
  refine balance h.bounds hd hb hk h₁ h₂ p.left p.right p.split hh p.factor ?_
  obtain ⟨z,hz⟩:=Finset.card_pos.mp (lt_of_lt_of_le Dp (exposed_size h p))
  obtain ⟨hz',ha'⟩:=mem_filter.mp hz
  intro he
  exact motion_live p.left p.right p.split (h.equation z hz') ha' (scene_slope h z hz')
    (by rw [he,map_zero,map_zero])

variable {A₀ M R:Poly k}
theorem Balance.dual (h:Balance A₀ M G) (h₁:IsRelPrime R (pderiv 0 A₀))
    (h₂:IsRelPrime R M) (hr:R∣A₀) : R∣η G := by
  apply (h₂.mul_right h₁).dvd_of_dvd_mul_left
  have hh:R∣(M*pderiv 0 A₀-A₀*pderiv 0 M)*η G :=
    (show Balance A₀ M G from h).symm ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr _) _
  rw [sub_mul] at hh
  exact (dvd_sub_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hr _) _)).mp hh

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A M R B N:Poly k} {n m:ℕ}

theorem scaled (h:A=R^n*B) :
    B*R*θ A=A*((n:Poly k)*θ R*B+R*θ B) := by
  subst A
  cases n with
  | zero => simp;ring
  | succ n =>
    rw [pderiv_mul,pderiv_pow,Nat.add_sub_cancel,pow_succ]
    ring

theorem Balance.reduce (h:Balance A M G) (ha:A≠0) (hm:M≠0)
    (he:A=R^n*B) (hf:M=R^m*N) :
    ((n:Poly k)-m)*θ R*B*N*η G=
      R*(B*N*δ (δ G)-(N*θ B-B*θ N)*η G) := by
  have hx:=scaled he
  have hy:=scaled hf
  apply mul_left_cancel₀ (mul_ne_zero ha hm)
  unfold Balance at h
  linear_combination
    B*N*R*h - N*M*η G*hx + B*A*η G*hy


end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
variable {A B:Four k}

def Solid (H:Poly k) := degreeOf 1 H=0 ∧ degreeOf 2 H=0 ∧ degreeOf 3 H=0

theorem lever (hm:weightedTotalDegree heat F≤3) (hh:weightedTotalDegree heat G=2)
    (hn:F≠0) (hf:F=G*Q) (ht:degreeOf 3 F≤degreeOf 3 G) :
    Solid (δ Q) ∧ δ (η F)=δ Q*η G := by
  subst F
  have hn₁:=left_ne_zero_of_mul hn
  have hn₂:=right_ne_zero_of_mul hn
  rw [weight_mul _ hn₁ hn₂,hh] at hm
  rw [degreeOf_mul_eq hn₁ hn₂] at ht
  have hw:degreeOf 2 Q=0 := by
    apply Nat.eq_zero_of_le_zero
    refine degreeOf_le_iff.mpr (fun i hi=>?_ )
    have hx:=le_weightedTotalDegree heat hi
    rw [heat_eq] at hx
    omega
  have hv:degreeOf 1 Q≤1 := by
    refine degreeOf_le_iff.mpr (fun i hi=>?_ )
    have hx:=le_weightedTotalDegree heat hi
    rw [heat_eq] at hx
    omega
  have hv₁:degreeOf 1 (η G)=0 := by
    apply Nat.eq_zero_of_le_zero
    refine degreeOf_le_iff.mpr (fun i hi=>?_ )
    have hi':i+Finsupp.single 2 1∈G.support := by
      by_contra he
      apply mem_support_iff.mp hi
      simp [coeff_pderiv,notMem_support_iff.mp he]
    have hx:=le_weightedTotalDegree heat hi'
    simp [heat_eq,Finsupp.single_apply] at hx
    omega
  constructor
  · have h₁:=part_bound Q 1 1
    have h₂:=part_bound Q 2 1
    have h₃:=part_bound Q 3 1
    simp at h₁ h₂ h₃
    unfold Solid
    omega
  rw [pderiv_mul,part_static hw,mul_zero,add_zero,pderiv_mul,part_static hv₁,zero_mul,
    zero_add,mul_comm]

theorem axis_live (h:Scene Γ g S T I site value F) (hd:Fixed D) (hb:Fixed B)
    (h₁:rate F 1=K*B) (h₂:rate F 2=K*D) :
    em (axis (rate F 0) K) * em D≠0 := by
  have hx:wr 2 (rate F 1) (rate F 2)=0:=by
    rw [h₁,h₂,wr,pderiv_mul,pderiv_mul,hb.still (.inl rfl),hd.still (.inl rfl)]
    ring
  have hh:=bottom_live h (.inl rfl) hx
  have he:wr 2 (rate F 0) (rate F 2)=axis (rate F 0) K * D := by
    rw [h₂,axis,wr,wr,pderiv_mul,hd.still (.inl rfl)]
    ring
  rw [he] at hh
  rw [←map_mul]
  intro hz
  have hu:=Cramer.forward_embed (axis (rate F 0) K * D)
  rw [hz,map_zero] at hu
  exact hh (Polynomial.C_eq_zero.mp hu.symm)

theorem scene_lever (h:Scene Γ g S T I site value F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (hh:weightedTotalDegree heat G=2) (ht:degreeOf 3 G=2)
    (hd:Fixed D) (hb:Fixed B) (hk:Pure K)
    (h₁:rate F 1=K*B) (h₂:rate F 2=K*D) :
    ∃R:Poly k, Solid R ∧ R≠0 ∧
      2 * em (axis (rate F 0) K)*em D=R*η G := by
  have hQ:η F=Q := by
    rw [p.split,map_add,pderiv_mul,pderiv_X_self,p.left.deriv,p.right.deriv,zero_mul,zero_add,
      zero_add,mul_one]
  obtain ⟨ha,hb'⟩:=parts h.bounds hd hb p.split hQ h₁ h₂
  obtain ⟨hu,hv⟩:=width_pair hk p.split ha hb'
  have hL:=(motion_extract p.left p.right hk p.split ha hb').1
  have h₂k:(2:k)≠0:=by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  have h₂p:(2:Poly k)≠0:=by
    rw [←map_ofNat C 2,←map_ofNat Polynomial.C 2]
    exact (map_ne_zero_iff C (C_injective _ _)).mpr (Polynomial.C_ne_zero.mpr h₂k)
  have hx:2*em (axis (rate F 0) K)*em D≠0 := by
    rw [mul_assoc]
    exact
      mul_ne_zero h₂p (axis_live h hd hb h₁ h₂)
  have hn:motion P Q≠0 := by intro hz;rw [hz,map_zero,map_zero] at hL;exact hx hL.symm
  obtain ⟨R,hR⟩:=p.factor
  have ht':degreeOf 3 (motion P Q) ≤degreeOf 3 G := by
    rw [ht]
    exact ((size_iff ..).mp
      (motion_cap p.left p.right (le_trans Dp h.total_bounds.1) Dp).1).2.2
  obtain ⟨hs,he⟩:=lever (heat_bound p.left p.right hu hv) hh hn hR ht'
  have he':=hL.symm.trans he
  exact ⟨_,hs,left_ne_zero_of_mul (he' ▸ hx),he'⟩

end Radius
end
section
namespace Radius

theorem Solid.mul (hp:Solid P) (hq:Solid Q) : Solid (P*Q) := by
  obtain ⟨h₁,h₂,h₃⟩:=hp
  obtain ⟨h₄,h₅,h₆⟩:=hq
  refine ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans ?_),
    Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans ?_),
    Nat.eq_zero_of_le_zero ((degreeOf_mul_le ..).trans ?_)⟩ <;> omega

theorem Solid.factor (hp:Solid P) (hn:P≠0) (h:Q∣P) : Solid Q := by
  exact ⟨Nat.eq_zero_of_le_zero ((degree_dvd h hn _).trans hp.1.le),
    Nat.eq_zero_of_le_zero ((degree_dvd h hn _).trans hp.2.1.le),
    Nat.eq_zero_of_le_zero ((degree_dvd h hn _).trans hp.2.2.le)⟩

theorem solid_embed (hd:Fixed D) : Solid (em D) :=
  ⟨Nat.eq_zero_of_le_zero (Cramer.degree_embed D 1),
    Nat.eq_zero_of_le_zero ((Cramer.degree_embed D 2).trans hd.1.le),
    Nat.eq_zero_of_le_zero ((Cramer.degree_embed D 3).trans hd.2.le)⟩

theorem solid_one : Solid (1:Poly k) := by simp [Solid]
theorem solid_two : Solid (2:Poly k) := by rw [←map_ofNat C 2];simp [Solid]

def Cleared (P:Poly k) := ∀Q:Poly k,Solid Q→Q≠0→IsRelPrime P Q

theorem carry (hp:P≠0) : ∃ A M:Poly k,P=A*M ∧ Solid A ∧ Cleared M := by
  induction P using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ f hu =>
    exact ⟨f,1,(mul_one f).symm,solid_one.factor one_ne_zero hu.dvd,
      fun _ _ _ => isRelPrime_one_left⟩
  | h₃ f p hf h ih =>
    obtain ⟨A,M,rfl,ha,hm⟩:=ih hf
    by_cases hs:Solid p
    · exact ⟨p*A,M,(mul_assoc ..).symm,hs.mul ha,hm⟩
    refine ⟨A,p*M,by ring,ha,fun q hq hn => ?_⟩
    exact (h.irreducible.isRelPrime_iff_not_dvd.mpr (fun hv=>hs (hq.factor hn hv))).mul_left
      (hm q hq hn)

variable {A M R E:Poly k}
theorem shared (hm:2*M*A≠0) (ha:Solid A) (hr:Solid R)
    (he:2*M*A=R*E) :
    ∃ B N W:Poly k, M=B*W ∧ E=N*W ∧ Solid B ∧ Solid N ∧ Cleared W ∧ 2*B*A=R*N := by
  have hM:=right_ne_zero_of_mul (left_ne_zero_of_mul hm)
  have h₀:R*E≠0:=he ▸ hm
  obtain ⟨B,W,hB,hb,hw⟩:=carry hM
  have ht:W∣R*E:=by
    rw [←he,hB]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left ..) _) _
  obtain ⟨N,hN⟩:W∣E:=(hw R hr (left_ne_zero_of_mul h₀)).dvd_of_dvd_mul_left ht
  rw [hB] at hM he
  rw [hN] at he
  have hn:2*B*A=R*N := by
    apply mul_right_cancel₀ (right_ne_zero_of_mul hM)
    linear_combination he
  have hx:R*N≠0:=mul_ne_zero (left_ne_zero_of_mul h₀)
    (right_ne_zero_of_mul (show W*N≠0 by rw [←hN];exact right_ne_zero_of_mul h₀))
  have hi:Solid (R*N):=by rw [←hn];exact (solid_two.mul hb).mul ha
  exact ⟨B,N,W,hB,hN.trans (mul_comm ..),hb,hi.factor hx (dvd_mul_left ..),hw,hn⟩
end Radius
end
section
namespace Radius
open Panel
variable {A B M:Four k}
local notation "τ" => Tag.transport

theorem transport_axis (hu:Fixed U) (hv:Fixed V) (hk:Pure K) (hc:Central U V Zeta) :
    invariant U V Zeta (axis Zeta K) := by
  have h₁:τ U V (pderiv 2 Zeta)=pderiv 2 (τ U V Zeta) := by
    have ht:pderiv 2 (2:Four k)=0:=by rw [←map_ofNat C 2,pderiv_C]
    simp only [Tag.transport,map_sub,pderiv_mul,ht,hu.still (.inl rfl),
      hv.still (.inl rfl),pderiv_comm 2 0 Zeta,pderiv_comm 2 1 Zeta]
    ring
  have hh:Zeta*τ U V (pderiv 2 Zeta)=τ U V Zeta*pderiv 2 Zeta:=by
    rw [h₁];exact sub_eq_zero.mp hc
  simp only [invariant,axis,wr,Tag.transport,pderiv_mul,map_sub,hk.still (.inl rfl),
    hk.still (.inr rfl),(pure_part hk).still (.inl rfl),(pure_part hk).still (.inr rfl)] at *
  linear_combination K*hh

theorem axe (hd:Fixed D) (hu:Fixed U) (hv:Fixed V) (A K:Four k) :
    axis (centerPoly A K D U V) K = -4*V*axis A K := by
  have ht:pderiv 2 (4:Four k)=0:=by rw [←map_ofNat C 4,pderiv_C]
  simp only [axis,wr,centerPoly,pow_two,map_sub,pderiv_mul,ht,hu.still (.inl rfl),
    hv.still (.inl rfl),hd.still (.inl rfl)]
  ring

theorem remove_both (hn:M≠0) (hi:invariant U V (M*A) (M*B)) :
    invariant U V A B := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  simp only [invariant,Tag.transport,pderiv_mul] at hi ⊢
  linear_combination hi

theorem stationary (hA:AxisPair A) (hK:AxisPair K) (hk:Pure K)
    (hd:Fixed D) (hu:Fixed U) (hv:Fixed V) (hn:V≠0)
    (hc:Central U V (centerPoly A K D U V)) (ht:LastAxis U V (centerPoly A K D U V))
    {s t:k} (hp:axisPanel (cs (shade K A s t)) (ct (shade K A s t)) (cu (shade K A s t))≠0) :
    ∃ Zeta:Four k, Fixed Zeta ∧ Zeta≠0 ∧ invariant U V Zeta (axis A K) := by
  have hx:=transport_axis hu hv hk hc
  rw [axe hd hu hv] at hx
  have hm:-(4:Four k)*V≠0:=by
    have he:(4:k)≠0 := by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 4).mp Dp
    apply mul_ne_zero _ hn
    rw [neg_ne_zero,←map_ofNat C 4]
    exact (map_ne_zero_iff C (C_injective _ _)).mpr he
  let W:=shade K A s t
  obtain ⟨h₁,_,_⟩:=cols_tied hA hK hk hd hu hv hc ht s t
  refine ⟨cs W,?_,?_,remove_both hm (linked (center_nonzero hk hd hu hv hn hp) h₁ hx)⟩
  · have hu' (i:Fin 4) (hi:i=2 ∨ i=3) : degreeOf i (cs W)=0 := by
      apply Nat.eq_zero_of_le_zero
      apply (degreeOf_sub_le ..).trans
      exact max_le ((clip_limit ..).1.cap hi).le ((clip_limit ..).1.cap hi).le
    exact ⟨hu' _ (.inl rfl),hu' _ (.inr rfl)⟩
  intro he
  apply hp
  change cs (shade K A s t)=0 at he
  simp [he,axisPanel,axisMinor]

def side (B D P:Poly k) := 2*D*dx P-B*pderiv 0 P
theorem advect (hd:Fixed Zeta) (hn:Zeta≠0) (hi:invariant U V Zeta M)
    (hc:Cleared P) (hp:P∣em M) (D:Four k) :
    P∣side (em (D*U)) (em (D*V)) (em M) := by
  have hx:em Zeta≠0:=by
    intro he
    have hm:=Cramer.forward_embed Zeta
    rw [he,map_zero] at hm
    exact hn (Polynomial.C_eq_zero.mp hm.symm)
  apply (hc (em Zeta) (solid_embed hd) hx).dvd_of_dvd_mul_left
  have he:=congrArg (em) (show Zeta*τ U V M=τ U V Zeta*M from hi)
  simp only [Tag.transport,map_mul,map_sub,map_ofNat] at he
  have hh:em Zeta*side (em (D*U)) (em (D*V)) (em M) = em D*em (τ U V Zeta)*em M := by
    simp only [side,dx_embed,vy_embed,Tag.transport,map_mul,map_sub,map_ofNat]
    linear_combination em D*he
  rw [hh]
  exact dvd_mul_of_dvd_right hp _
end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B M:Four k}

def lin (B D:Poly k):=B+2*D*MvPolynomial.X 1

theorem movement (M B D:Four k) :
    δ (δ (em M*drift (slab B D)-drift (em M)*slab B D)) =
    em M*δ (δ (drift (slab B D)))-2*em D*drift (em M)-
      2*lin (em B) (em D)*θ (em M) := by
  rw [vy_embed,drift_embed]
  generalize drift (slab B D)=H
  simp only [slab,lin,pow_two,map_sub,map_add,pderiv_mul,vv_embed,pderiv_X_self,
    Derivation.map_one_eq_zero,map_zero,mul_zero,zero_mul,zero_add,add_zero,mul_one,one_mul]
  ring

theorem second (hk:Pure K) (hP:F=P+Q*MvPolynomial.X 2)
    (h:F=em K*slab B D+em A) (hQ:Q=em (pderiv 2 K)*slab B D+em (pderiv 2 A)) :
    δ (δ (motion P Q)) =
    em (axis A K)*δ (δ (drift (slab B D)))-2*em D*drift (em (axis A K))-
      2*lin (em B) (em D)*θ (em (axis A K)) := by
  have ht:δ (δ (timePart (em A) (em (pderiv 2 A))))=0 := by
    simp only [timePart,drift_embed,map_sub,map_add,pderiv_mul,vv_embed,pderiv_X_self,
      Derivation.map_one_eq_zero,map_zero,mul_zero,zero_mul,zero_add,add_zero,sub_zero]
  have hs:δ (δ (speedPart P Q))=0:=by
    have h₂:δ (2:Poly k)=0:=by rw [←map_ofNat C 2,pderiv_C]
    rw [(speed_mixed hk hP h hQ).1,pderiv_mul,pderiv_mul,h₂,vv_embed,vv_embed]
    ring
  have hn:δ (MvPolynomial.X 2:Poly k)=0:=pderiv_X_of_ne Dp
  rw [motion,map_add,map_add,(mixed hk hP h hQ).1,map_add,map_add,ht,add_zero,movement]
  rw [pderiv_mul,hn,mul_zero,add_zero,pderiv_mul,hs,hn,zero_mul,mul_zero,add_zero,add_zero]

theorem first (hp:Low P d b l) (hq:Low Q d b l)
    (hk:Pure K) (hP:F=P+Q*MvPolynomial.X 2)
    (h:F=em K*slab B D+em A) (hQ:Q=em (pderiv 2 K)*slab B D+em (pderiv 2 A)) :
    η (motion P Q)=lin (em B) (em D)*em (axis A K) := by
  rw [motion,map_add,pderiv_mul,pderiv_X_self,(time_low hp hq).deriv,(speed_low hp hq).deriv,
    zero_mul,zero_add,zero_add,mul_one,(mixed hk hP h hQ).2]
  simp only [slab,lin,pow_two,map_add,pderiv_mul,vv_embed,pderiv_X_self]
  ring
end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)

variable {A B M R E W:Poly k}

theorem Balance.swap (h:Balance A M G) (hm:M≠0)
    (hr:R*η G=lin B A*M) :
    A*(R*δ (δ G)+lin B A*θ M)=lin B A*M*θ A := by
  unfold Balance at h
  apply mul_left_cancel₀ hm
  linear_combination -R*h + (M*θ A-A*θ M)*hr

theorem shift_speed (h:W*η G=2*M*A) :
    drift W*η G+W*drift (η G)=2*M*drift A+2*A*drift M := by
  have h₀:drift (2:Poly k)=0 := by
    rw [←map_ofNat C 2,drift,dx_C,pderiv_C,←map_ofNat Polynomial.C 2,
      Polynomial.derivative_C,map_zero,mul_zero,add_zero]
  have he:=congrArg drift h
  rw [drift_product,drift_product,drift_product,h₀] at he
  linear_combination he

def kick (G:Poly k):= δ G+drift (η G)

theorem relation (h:Balance A M G) (hm:M≠0) (hr:R*η G=lin B A*M)
    (hw:W*η G=2*M*A)
    (he:R*δ (δ G)+2*W*δ G=M*E-2*A*drift M-2*lin B A*θ M) :
    2*A*W*kick G=M*(A*E+4*A*drift A-lin B A*θ A)-2*A*drift W*η G+A*side B A M := by
  have hs:side B A M=2*A*drift M-lin B A*θ M := by rw [side,drift,lin];ring
  rw [kick,hs]
  linear_combination A*he - h.swap hm hr + 2*A*shift_speed hw

theorem kick_dvd (hc:Cleared P) (hm:M≠0) (ha:Solid A) (han:A≠0)
    (hw:Solid W) (hwn:W≠0) (hd:P∣M) (hs:P∣side B A M) (ht:P∣η G)
    (h:Balance A M G) (hr:R*η G=lin B A*M)
    (hw':W*η G=2*M*A)
    (he:R*δ (δ G)+2*W*δ G=M*E-2*A*drift M-2*lin B A*θ M) :
    P∣kick G := by
  have h₂k:(2:k)≠0:=by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  have h₂p:(2:Poly k)≠0:=by
    rw [←map_ofNat C 2,←map_ofNat Polynomial.C 2]
    exact (map_ne_zero_iff C (C_injective _ _)).mpr (Polynomial.C_ne_zero.mpr h₂k)
  apply (hc _ ((solid_two.mul ha).mul hw) (mul_ne_zero (mul_ne_zero h₂p han) hwn)).dvd_of_dvd_mul_left
  rw [relation h hm hr hw' he]
  exact dvd_add (dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_right ht _))
    (dvd_mul_of_dvd_right hs _)
end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
variable {A B:Four k} {M R:Poly k}

theorem split_second (hr:Solid (δ R)) (h:F=G*R) :
    R*δ (δ G)+2*δ R*δ G=δ (δ F) := by
  rw [h,pderiv_mul,map_add,pderiv_mul,pderiv_mul,part_static hr.1]
  ring

theorem scene_kick (h:Scene Γ g S T I site value F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (hh:weightedTotalDegree heat G=2) (ht:degreeOf 3 G=2)
    (hd:Fixed D) (hb:Fixed B) (hk:Pure K)
    (h₁:rate F 1=K*B) (h₂:rate F 2=K*D)
    (hc:Cleared M) (he:M∣em (axis (rate F 0) K))
    (hw:M∣η G) (hs:M∣side (em B) (em D) (em (axis (rate F 0) K))) :
    M∣kick G := by
  have hQ:η F=Q := by
    rw [p.split,map_add,pderiv_mul,pderiv_X_self,p.left.deriv,p.right.deriv,
      zero_mul,zero_add,zero_add,mul_one]
  obtain ⟨ha,hb'⟩:=parts h.bounds hd hb p.split hQ h₁ h₂
  obtain ⟨hu,hv⟩:=width_pair hk p.split ha hb'
  have hh':=heat_bound p.left p.right hu hv
  have hl:=axis_live h hd hb h₁ h₂
  have hL:=(motion_extract p.left p.right hk p.split ha hb').1
  have h₂k:(2:k)≠0:=by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  have h₂p:(2:Poly k)≠0:=by
    rw [←map_ofNat C 2,←map_ofNat Polynomial.C 2]
    exact (map_ne_zero_iff C (C_injective _ _)).mpr (Polynomial.C_ne_zero.mpr h₂k)
  have hx:2*em (axis (rate F 0) K)*em D≠0 := by rw [mul_assoc];exact mul_ne_zero h₂p hl
  have hn:motion P Q≠0 := by intro hz;rw [hz,map_zero,map_zero] at hL;exact hx hL.symm
  obtain ⟨R,hR⟩:=p.factor
  have hr:R≠0:=right_ne_zero_of_mul (hR ▸ hn)
  obtain ⟨hsize,hv'⟩:=motion_cap p.left p.right (le_trans Dp h.total_bounds.1) Dp
  have ht':degreeOf 3 (motion P Q)≤degreeOf 3 G := by
    rw [ht]
    exact ((size_iff ..).mp hsize).2.2
  obtain ⟨hδ,hhδ⟩:=lever hh' hh hn hR ht'
  have hw':=hhδ.symm.trans hL
  have hη:η R=0 := by
    rw [hR,degreeOf_mul_eq p.prime.ne_zero hr,p.linear] at hv'
    exact part_static (by omega)
  have hr₁:=first p.left p.right hk p.split ha hb'
  rw [hR,pderiv_mul,hη,mul_zero,add_zero,mul_comm] at hr₁
  exact kick_dvd hc (left_ne_zero_of_mul hl) (solid_embed hd) (right_ne_zero_of_mul hl)
    hδ (left_ne_zero_of_mul (show δ R*η G≠0 by rw [hw'];exact hx)) he hs hw
    (scene_balance h p hh hd hb hk h₁ h₂) hr₁ hw' ((split_second hδ hR).trans
      (second hk p.split ha hb'))
end Radius
end
section
namespace Radius
open Panel
local notation "η" => pderiv (2:Fin 4)

def Merged (F G:Poly k) : Prop :=
  ∃ (K D U V:Four k) (M N W:Poly k),
    Pure K ∧ Fixed D ∧ Fixed U ∧ Fixed V ∧
    rate F 1=K*(D*U) ∧ rate F 2=K*(D*V) ∧
    em (axis (rate F 0) K)=M*W ∧ η G=N*W ∧
    Solid M ∧ Solid N ∧ Cleared W ∧
    N∣2*M*em (D*V) ∧ W∣kick G ∧
    Balance (em (D*V)) (M*W) G

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {a r:k} {n:ℕ}
def tick (a:k) : Poly k := C (px-pc a)
def ray (a r:k) : Poly k →+* Poly k :=
  eval₂Hom C ![C (pc r)+tick a*MvPolynomial.X 1,MvPolynomial.X 1,0,MvPolynomial.X 3]

theorem two_half :
    2*C (pc ((2:k)⁻¹))=(1:Poly k) := by
  have h:(2:k)≠0:= by exact_mod_cast mt (CharP.cast_eq_zero_iff k 2130706433 2).mp Dp
  rw [←map_ofNat C 2,←map_ofNat pc 2,←map_mul,←map_mul,mul_inv_cancel₀ h,map_one,map_one]

theorem tube_tilt (a r:k) (F:Poly k) :
    tick a * tube a r (δ F)+2*tube a r (η F)=
      tick a * δ (tube a r F)+2*η (tube a r F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [tube]
  | add P Q hp hq =>
    simp only [map_add] at *
    linear_combination hp+hq
  | mul_X P i hp =>
    have hx:tick a*tube a r (δ (MvPolynomial.X i))+2*tube a r (η (MvPolynomial.X i))=
        tick a*δ (tube a r (MvPolynomial.X i))+2*η (tube a r (MvPolynomial.X i)) := by
      fin_cases i <;> simp [tick,tube,pderiv_X,pderiv_mul,pderiv_pow,Pi.single_apply]
      linear_combination (C px-C (pc a))^2*two_half (k:=k)
    simp only [map_add,pderiv_mul,map_mul]
    linear_combination tube a r (MvPolynomial.X i)*hp + tube a r P*hx

theorem tube_slide (a r:k) (F:Poly k) :
    2*tick a * tube a r (η F)=2*tick a * η (tube a r F)+θ (tube a r F) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [tube]
  | add P Q hp hq =>
    simp only [map_add] at *
    linear_combination hp+hq
  | mul_X P i hp =>
    have hx:2*tick a*tube a r (η (MvPolynomial.X i))=2*tick a*η (tube a r (MvPolynomial.X i))+θ (tube a r (MvPolynomial.X i)) := by
      fin_cases i <;> simp [tick,tube,pderiv_X,pderiv_mul,pderiv_pow,Pi.single_apply]
      linear_combination (C px-C (pc a))^3*two_half (k:=k)
    simp only [map_add,pderiv_mul,map_mul]
    linear_combination tube a r (MvPolynomial.X i)*hp + tube a r P*hx

def zeroes : Poly k →+* Poly k := eval₂Hom C ![0,MvPolynomial.X 1,0,MvPolynomial.X 3]

theorem lower (a r:k) (P:Poly k) : zeroes (tube a r P)=ray a r P := by
  have hh:zeroes.comp (tube a r)=ray a r := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [tube,zeroes,ray]
    intro i
    fin_cases i <;> simp [tube,zeroes,ray,tick]
  exact DFunLike.congr_fun hh P

theorem ray_time (a r:k) (P:Poly k) : dx (ray a r P) = ray a r (drift P) := by
  have hz (i:Fin 4) : dx (MvPolynomial.X i:Poly k)=0 := by
    have he:=dx_mul_X (1:Poly k) i
    simpa [show dx (1:Poly k)=0 by rw [←map_one C,dx_C,Polynomial.derivative_one,map_zero]] using he
  have hx (i:Fin 4):dx (ray a r (MvPolynomial.X i))=ray a r (drift (MvPolynomial.X i)) := by
    fin_cases i <;> simp [ray,tick,drift,hz,pderiv_X,Pi.single_apply,dx_add,dx_product,dx_C,
      show dx (0:Poly k)=0 by rw [←map_zero C,dx_C,map_zero,map_zero]]
    rw [←map_sub,dx_C,Polynomial.derivative_sub,Polynomial.derivative_C,Polynomial.derivative_X,sub_zero,map_one]
  induction P using MvPolynomial.induction_on with
  | C c => simp [ray,drift,dx_C]
  | add P Q hp hq =>
    have hd:drift (P+Q)=drift P+drift Q:=by rw [drift,drift,drift,dx_add,map_add];ring
    rw [hd,map_add,map_add,dx_add,hp,hq]
  | mul_X P i hp => rw [map_mul,dx_product,drift_product,map_add,map_mul,map_mul,hp,hx]

theorem tick_dvd (h:tick a^n∣P) (i:Fin 4) : tick a^n∣pderiv i P := by
  obtain ⟨R,hR⟩:=h
  refine ⟨pderiv i R,?_⟩
  rw [hR,tick,←map_pow,pderiv_C_mul]

theorem reduce (h:tick a^n∣tube a r G) :
    tick a^n∣tick a*ray a r (δ G)+2*ray a r (η G) := by
  have ht:tick a^n∣tick a*tube a r (δ G)+2*tube a r (η G) := by
    rw [tube_tilt]
    exact dvd_add (dvd_mul_of_dvd_right (tick_dvd h 1) _) (dvd_mul_of_dvd_right (tick_dvd h 2) _)
  simpa only [map_pow,map_add,map_mul,lower,map_ofNat,
    show zeroes (tick a)=tick a by simp [tick,zeroes]] using map_dvd zeroes ht

theorem tick_ne (a:k) : tick a≠0 := C_ne_zero.mpr (Polynomial.X_sub_C_ne_zero _)
theorem drop (h:tick a^(n+1)∣tube a r G) : tick a^n∣ray a r (η G) := by
  have ht:tick a^(n+1)∣2*tick a*tube a r (η G) := by
    rw [tube_slide]
    exact dvd_add (dvd_mul_of_dvd_right (tick_dvd h 2) _) (tick_dvd h 0)
  have hs:tick a^(n+1)∣2*tick a*ray a r (η G) := by
    simpa only [map_pow,map_add,map_mul,lower,map_ofNat,
      show zeroes (tick a)=tick a by simp [tick,zeroes]] using map_dvd zeroes ht
  rw [pow_succ'] at hs
  apply (mul_dvd_mul_iff_left (tick_ne a)).mp
  have hh:=dvd_mul_of_dvd_right hs (C (pc ((2:k)⁻¹)))
  convert hh using 1
  linear_combination -tick a * ray a r (η G) * two_half (k:=k)

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {a r:k} {n:ℕ} {N M W H:Poly k}

theorem tick_time (a:k) : dx (tick a)=1 := by
  rw [tick,dx_C,Polynomial.derivative_sub,Polynomial.derivative_C,
    Polynomial.derivative_X,sub_zero,map_one]

theorem tick_pow (n:ℕ) (a:k) : tick a*dx (tick a^n)=(n:Poly k)*tick a^n := by
  induction n with
  | zero => simp [show dx (1:Poly k)=0 by rw [←map_one C,dx_C,Polynomial.derivative_one,map_zero]]
  | succ n ih =>
    rw [pow_succ,dx_product,tick_time,Nat.cast_succ]
    linear_combination tick a*ih

theorem tick_shift (h:tick a^n∣P) : tick a^(n+1)∣tick a*dx P-(n:Poly k)*P := by
  obtain ⟨R,hR⟩:=h
  refine ⟨dx R,?_⟩
  rw [hR,dx_product,pow_succ]
  linear_combination R*tick_pow n a

theorem local_kick (h:tick a^(n+1)∣tube a r G) :
    tick a^(n+1)∣tick a*ray a r (kick G)-((n:Poly k)-2)*ray a r (η G) := by
  convert dvd_add (reduce h) (tick_shift (drop h)) using 1
  rw [kick,map_add,ray_time]
  ring

theorem separate (h:tick a^(n+1)∣tube a r G)
    (hq:η G=N*W) (hk:kick G=W*H) :
    tick a^(n+1)∣ray a r W*(tick a*ray a r H-((n:Poly k)-2)*ray a r N) := by
  convert local_kick h using 1
  rw [hk,hq,map_mul,map_mul]
  ring

theorem absent (h:tick a^(n+1)∣tube a r G)
    (hq:η G=N*W) (hk:W∣kick G) (hx:¬ tick a∣ray a r N) (hn:(n:k)≠2) :
    tick a^(n+1)∣ray a r W := by
  obtain ⟨H,hH⟩:=hk
  have hp:Prime (tick a) := (prime_C_iff _).mpr (Polynomial.prime_X_sub_C a)
  have ht:¬tick a∣tick a*ray a r H-((n:Poly k)-2)*ray a r N := by
    intro hd
    have hd':= (dvd_sub_right (dvd_mul_right (tick a) (ray a r H))).mp hd
    have hs:tick a∣(n:Poly k)-2:=(hp.dvd_or_dvd hd').resolve_right hx
    apply hp.not_unit
    apply isUnit_of_dvd_unit hs
    have hu:IsUnit ((n:k)-2):=isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)
    simpa only [map_sub,map_natCast,map_ofNat] using (hu.map pc).map (C (σ:=Fin 4))
  exact ((hp.irreducible.isRelPrime_iff_not_dvd.mpr ht).pow_left).dvd_of_dvd_mul_right
    (separate h hq hH)
end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Poly k}

theorem swing (hk:Pure K) (hP:F=P+Q*MvPolynomial.X 2)
    (h:F=em K*slab B D+em A) (hQ:Q=em (pderiv 2 K)*slab B D+em (pderiv 2 A)) :
    em K*motion P Q =
      em (axis A K)*(drift F+δ F*MvPolynomial.X 2) - F*drift (em (axis A K)) := by
  have ha:em (axis A K) = em K*Q - em (pderiv 2 K)*F := by
    rw [axis,wr,hQ,h,map_sub,map_mul,map_mul]
    ring
  have h₁:timePart P Q=timePart F Q := by simpa using centered_time hP 1
  have h₂:speedPart P Q=speedPart F Q := by simpa using centered_speed hP 1
  have ht:δ (em K*Q - em (pderiv 2 K)*F)=0 := by rw [←ha,vv_embed]
  rw [map_sub,pderiv_mul,pderiv_mul,vv_embed,vv_embed] at ht
  rw [ha,motion,h₁,h₂,timePart,speedPart,drift_sub,drift_product,drift_product,pure_embed hk,
    pure_embed (pure_part hk)]
  linear_combination - F * MvPolynomial.X 2 * ht

theorem common_motion (hK:Pure K) (hP:F=P+Q*MvPolynomial.X 2)
    (h:F=em K*slab B D+em A) (hQ:Q=em (pderiv 2 K)*slab B D+em (pderiv 2 A))
    (hR:motion P Q=G*R) (hw:R*η G=lin (em B) (em D)*em (axis A K))
    (ha:em (axis A K)=M*W) (hg:η G=N*W) (hW:W≠0) :
    M∣F*W*(N*drift M) := by
  have hr:R*N=lin (em B) (em D)*M:=by
    apply mul_right_cancel₀ hW
    rw [mul_assoc,←hg,hw,ha,mul_assoc]
  have hs:=swing hK hP h hQ
  rw [hR,ha,drift_product] at hs
  refine ⟨W*N*(drift F+δ F*MvPolynomial.X 2)-F*N*drift W-em K*G*lin (em B) (em D),?_⟩
  linear_combination N*hs-em K*G*hr

theorem common_drift (hp:Prime F) (hv:degreeOf 1 F=2)
    (hs:Solid M) (hm:M≠0) (hc:Cleared W) (hd:M∣F*W*(N*drift M)) :
    M∣N*drift M := by
  have hx:IsRelPrime F M := by
    apply hp.irreducible.isRelPrime_iff_not_dvd.mpr
    intro he
    have hh:=degree_dvd he hm 1
    rw [hs.1,hv] at hh
    omega
  exact ((hx.mul_left (hc M hs hm)).symm).dvd_of_dvd_mul_left hd

end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B M N W R:Poly k}

theorem drift_log (hs:Solid M) (hn:Solid N) (h:M∣N*drift M) :
    M∣N*θ M ∧ M∣N*dx M := by
  have hd:δ (dx M)=0:=part_static (Nat.eq_zero_of_le_zero ((dx_bound ..).trans hs.1.le))
  have hh:δ (θ M)=0:=part_static (Nat.eq_zero_of_le_zero
    ((part_bound M 1 0).trans (by rw [hs.1];simp)))
  have ht:M∣N*θ M := by
    obtain ⟨P,hP⟩:=h
    have hx:=congrArg (δ) hP
    rw [pderiv_mul,pderiv_mul,part_static hs.1,part_static hn.1,drift,map_add,hd,pderiv_mul,
      pderiv_X_self,hh] at hx
    exact ⟨δ P,by simpa using hx⟩
  refine ⟨ht,?_⟩
  rw [drift,mul_add] at h
  exact (dvd_add_left (show M∣N*(MvPolynomial.X 1*θ M) by rw [mul_left_comm];exact dvd_mul_of_dvd_right ht _)).mp h

theorem balance_log (h:Balance A (M*W) G) (hη:η G=N*W) (hm:M≠0)
    (hw:W≠0) (hh:M∣N*θ M) (ha:A≠0) (hs:Solid A) (hc:Cleared W) :
    A∣N*θ A := by
  obtain ⟨Zeta,hZ⟩:=hh
  have he:W*(N*θ A)=A*(δ (δ G)+Zeta*W+N*θ W) := by
    apply mul_left_cancel₀ (mul_ne_zero hm hw)
    rw [Balance,hη,pderiv_mul] at h
    linear_combination h+A*W^2*hZ
  apply (hc A hs ha).symm.dvd_of_dvd_mul_left
  exact ⟨_,he⟩

theorem Balance.support (h:Balance A (M*W) G) (hη:η G=N*W) (hm:M≠0)
    (hw:W≠0) (hh:M∣N*drift M) (ha:A≠0) (hs:Solid A)
    (hc:Cleared W) (hs₁:Solid M) (hs₂:Solid N) :
    A∣N*θ A ∧ M∣N*θ M ∧ M∣N*dx M := by
  have hd:=drift_log hs₁ hs₂ hh
  exact ⟨balance_log h hη hm hw hd.1 ha hs hc,hd⟩
end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)

variable {A B:Four k} {M N W:Poly k}

theorem scene_drift (h:Scene Γ g S T I site value F)
    (p:Projected Γ g S T F P Q G (weightedTotalDegree Cramer.total F) 2)
    (hd:Fixed D) (hb:Fixed B) (hk:Pure K)
    (h₁:rate F 1=K*B) (h₂:rate F 2=K*D)
    (hs:Solid M) (hc:Cleared W) (he:em (axis (rate F 0) K)=M*W) (hw:η G=N*W) :
    M∣N*drift M := by
  have hQ:η F=Q := by
    rw [p.split,map_add,pderiv_mul,pderiv_X_self,p.left.deriv,p.right.deriv,
      zero_mul,zero_add,zero_add,mul_one]
  obtain ⟨ha,hb'⟩:=parts h.bounds hd hb p.split hQ h₁ h₂
  have hl:=axis_live h hd hb h₁ h₂
  have hMW:M*W≠0:=he ▸ left_ne_zero_of_mul hl
  have hr₁:=first p.left p.right hk p.split ha hb'
  obtain ⟨R,hR⟩:=p.factor
  have hm:η (motion P Q)≠0 := by
    obtain ⟨z,hz⟩:=Finset.card_pos.mp (lt_of_lt_of_le Dp (exposed_size h p))
    obtain ⟨hz',ha'⟩:=mem_filter.mp hz
    intro he
    exact motion_live p.left p.right p.split (h.equation z hz') ha' (scene_slope h z hz')
      (by rw [he,map_zero])
  have hn:R≠0:=by intro hz;rw [hR,hz,mul_zero,map_zero] at hm;exact hm rfl
  have hv':=(motion_cap p.left p.right (le_trans Dp h.total_bounds.1) Dp).2
  have hη:η R=0 := by
    rw [hR,degreeOf_mul_eq p.prime.ne_zero hn,p.linear] at hv'
    exact part_static (by omega)
  rw [hR,pderiv_mul,hη,mul_zero,add_zero,mul_comm] at hr₁
  exact common_drift h.prime h.velocity hs (left_ne_zero_of_mul hMW) hc
    (common_motion hk p.split ha hb' hR hr₁ he hw (right_ne_zero_of_mul hMW))

def Extracted (F G:Poly k) : Prop :=
  ∃ (K D U V:Four k) (M N W:Poly k),
    Pure K ∧ Fixed D ∧ Fixed U ∧ Fixed V ∧
    rate F 1=K*(D*U) ∧ rate F 2=K*(D*V) ∧
    em (axis (rate F 0) K)=M*W ∧ η G=N*W ∧
    Solid M ∧ Solid N ∧ Cleared W ∧
    N∣2*M*em (D*V) ∧ W∣kick G ∧ Balance (em (D*V)) (M*W) G ∧
    em (D*V)∣N*θ (em (D*V)) ∧ M∣N*θ M ∧ M∣N*dx M


end Radius
end
section
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
variable {A B:Four k} {M N W R:Poly k}

variable {L O:Poly k}
theorem peel_motion (hK:Pure K) (hP:F=P+Q*MvPolynomial.X 2)
    (h:F=em K*slab B D+em A) (hQ:Q=em (pderiv 2 K)*slab B D+em (pderiv 2 A))
    (hR:motion P Q=G*R) (hw:R*η G=lin (em B) (em D)*em (axis A K))
    (ha:em (axis A K)=M*W) (hg:η G=L*N*W) (hW:W≠0)
    (hL:L≠0) (hV:lin (em B) (em D)=L*O) :
    M∣F*W*(N*drift M) := by
  have hr:R*N=O*M:=by
    apply mul_left_cancel₀ hL
    apply mul_right_cancel₀ hW
    rw [←mul_assoc, mul_comm L R, mul_assoc R, mul_assoc R,←hg,hw,ha,hV]
    ring
  have hs:=swing hK hP h hQ
  rw [hR,ha,drift_product] at hs
  refine ⟨W*N*(drift F+δ F*MvPolynomial.X 2)-F*N*drift W-em K*G*O,?_⟩
  linear_combination N*hs-em K*G*hr



end Radius
end
section
namespace Radius
variable {M N:Poly k}
local notation "θ" => pderiv (0:Fin 4)

theorem higher (hp:M∣N*θ M) (hx:M∣F) : M∣N*θ F := by
  obtain ⟨Q,rfl⟩:=hx
  rw [pderiv_mul,mul_add,←mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (dvd_mul_right ..) _)

theorem higher_x (hp:M∣N*dx M) (hx:M∣F) : M∣N*dx F := by
  obtain ⟨Q,rfl⟩:=hx
  rw [dx_product,mul_add,←mul_assoc]
  exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (dvd_mul_right ..) _)

theorem ladder (hp:M∣N*θ M) (d:ℕ) (hx:M∣N^d*F) :
    M∣N^(d+1)*θ F := by
  cases d with
  | zero =>
    rw [pow_zero,one_mul] at hx
    simpa using higher hp hx
  | succ d =>
    have hv:=higher hp hx
    rw [pderiv_mul,pderiv_pow,Nat.add_sub_cancel,mul_add] at hv
    have ht:M∣N*((↑(d+1:ℕ):Poly k)*N^d*θ N*F) := by
      convert dvd_mul_of_dvd_right hx (((d+1:ℕ):Poly k)*θ N) using 1
      ring
    have he:=(dvd_add_right ht).mp hv
    rw [pow_succ']
    simpa only [mul_assoc] using he

theorem dx_pow (d:ℕ) (N:Poly k) : dx (N^(d+1))=((d+1:ℕ):Poly k)*N^d*dx N := by
  induction d with
  | zero => simp
  | succ n ih =>
    rw [pow_succ N (n+1),dx_product,ih,Nat.cast_succ (n+1),pow_succ N n]
    ring

theorem ladder_x (hp:M∣N*dx M) (d:ℕ) (hx:M∣N^d*F) :
    M∣N^(d+1)*dx F := by
  cases d with
  | zero =>
    rw [pow_zero,one_mul] at hx
    simpa using higher_x hp hx
  | succ d =>
    have hv:=higher_x hp hx
    rw [dx_product,dx_pow,mul_add] at hv
    have ht:M∣N*((↑(d+1:ℕ):Poly k)*N^d*dx N*F) := by
      convert dvd_mul_of_dvd_right hx (((d+1:ℕ):Poly k)*dx N) using 1
      ring
    have he:=(dvd_add_right ht).mp hv
    rw [pow_succ']
    simpa only [mul_assoc] using he
end Radius
end
end
section
set_option maxHeartbeats 200000
set_option maxRecDepth 15000
namespace Radius
variable {M N:Poly k} {i:Fin 4→₀ℕ}
local notation "θ" => pderiv (0:Fin 4)

theorem Solid.sub_zero (hs:Solid F) (hv:degreeOf 0 F=0) : F=C (F.coeff 0) := by
  apply MvPolynomial.ext
  intro i
  by_cases hi:i=0
  · subst i;simp
  have hx:i∉F.support := by
    intro hh
    apply hi
    ext j
    have hd:=monomial_le_degreeOf j hh
    obtain ⟨h₁,h₂,h₃⟩:=hs
    fin_cases j <;> simp_all
  rw [notMem_support_iff.mp hx,coeff_C]
  simp [hi,Ne.symm hi]

theorem Solid.theta (hs:Solid F) : Solid (θ F) := by
  obtain ⟨h₁,h₂,h₃⟩:=hs
  refine ⟨Nat.eq_zero_of_le_zero ((part_bound F 1 0).trans ?_),
    Nat.eq_zero_of_le_zero ((part_bound F 2 0).trans ?_),
    Nat.eq_zero_of_le_zero ((part_bound F 3 0).trans ?_)⟩ <;> omega

theorem derivative_top (hi:i∈F.support) (hd:degreeOf 0 F=i 0)
    (hb:i 0<2130706433) (hx:0 < i 0) :
    ∃j:Fin 4→₀ℕ,j∈(θ F).support ∧ degreeOf 0 (θ F)=j 0 ∧ i 0=j 0+1 ∧
      ((θ F).coeff j).natDegree ≤ (F.coeff i).natDegree := by
  let j:=i-Finsupp.single 0 1
  have he:j+Finsupp.single 0 1=i := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hx)
  have hj:j 0+1=i 0 := by
    simpa only [Finsupp.add_apply,Finsupp.single_eq_same] using
      congrArg (fun u:Fin 4→₀ℕ=>u 0) he
  have hp:(i 0:k)≠0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff k 2130706433]
    exact fun e=>hb.not_ge (Nat.le_of_dvd hx e)
  have hc:(θ F).coeff j=F.coeff i*(i 0:Polynomial k) := by
    rw [coeff_pderiv,he,←Nat.cast_succ,show (j 0).succ=i 0 from hj]
  have hmem:j∈(θ F).support:=mem_support_iff.mpr (by
    rw [hc]
    apply mul_ne_zero (mem_support_iff.mp hi)
    rw [←map_natCast Polynomial.C]
    exact Polynomial.C_ne_zero.mpr hp)
  refine ⟨j,hmem,le_antisymm ?_ (monomial_le_degreeOf _ hmem),hj.symm,?_⟩
  · have := part_bound F 0 0
    simp at this
    omega
  rw [hc,←map_natCast Polynomial.C]
  exact (Polynomial.natDegree_mul_le ..).trans (by simp)


end Radius
end
section
set_option maxHeartbeats 300000
set_option maxRecDepth 15000
namespace Radius
variable {M N:Poly k} {i:Fin 4→₀ℕ}
local notation "θ" => pderiv (0:Fin 4)

theorem last_coeff (hp:M∣N*θ M) {w:ℕ} (hF:Solid F) (hi:i∈F.support)
    (hd:degreeOf 0 F=i 0) (hb:i 0<2130706433) (hx:M∣N^w*F) :
    ∃ z:Polynomial k,z≠0 ∧ z.natDegree≤(F.coeff i).natDegree ∧ M∣N^(w+i 0)*C z := by
  generalize hi0:i 0=d
  induction d generalizing F i w with
  | zero =>
    have hv:degreeOf 0 F=0:=hd.trans hi0
    have hh:=hF.sub_zero hv
    have hii:i=0:=by
      by_contra hn
      apply mem_support_iff.mp hi
      conv_lhs => rw [hh]
      rw [coeff_C];simp [hn,Ne.symm hn]
    refine ⟨F.coeff i,mem_support_iff.mp hi,le_rfl,?_⟩
    rw [hii,←hh,Nat.add_zero]
    exact hx
  | succ d ih =>
    obtain ⟨j,hj,hd',hs,ht⟩:=derivative_top hi hd hb (by omega)
    obtain ⟨z,hz,he,hm⟩:=ih hF.theta hj hd' (by omega) (ladder hp _ hx) (by omega)
    exact ⟨z,hz,he.trans ht,by rw [show w+d.succ=w+1+d by omega];exact hm⟩

theorem head_coeff (hp:M∣N*θ M) (hM:Solid M) (hm:M≠0) (hb:degreeOf 0 M<2130706433) :
    ∃ z:Polynomial k,z≠0 ∧ M∣N^(degreeOf 0 M)*C z ∧
      ∃ i∈M.support,degreeOf 0 M=i 0 ∧ z.natDegree≤(M.coeff i).natDegree := by
  obtain ⟨i,hi,hd⟩:=Finset.exists_mem_eq_sup M.support (support_nonempty.mpr hm) (fun u=>u 0)
  rw [←degreeOf_eq_sup] at hd
  obtain ⟨z,hz,he,hh⟩:=last_coeff hp hM hi hd (by omega) (w:=0) (by simp)
  exact ⟨z,hz,by simpa only [hd,zero_add] using hh,i,hi,hd,he⟩
end Radius
end
section
set_option maxHeartbeats 200000
set_option maxRecDepth 2500
namespace Radius
variable {M N:Poly k}
local notation "θ" => pderiv (0:Fin 4)
local notation "pc" => Polynomial.C

theorem x_nonzero {z:Polynomial k} (hz:z≠0) (hx:0<z.natDegree) (hv:z.natDegree<2130706433) :
    z.derivative≠0 := by
  have hc:(z.natDegree:k)≠0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff k 2130706433]
    exact fun e=>hv.not_ge (Nat.le_of_dvd hx e)
  intro he
  have hh:z.derivative.coeff (z.natDegree-1)=0 := by rw [he];rfl
  rw [Polynomial.coeff_derivative,←Nat.cast_succ,Nat.sub_add_cancel hx,show (z.natDegree-1).succ=z.natDegree by omega] at hh
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hz) hc hh

theorem into_pow (hp:M∣N*dx M) {z:Polynomial k} {b d:ℕ} (hz:z≠0)
    (hb:z.natDegree<2130706433) (hd:z.natDegree≤b) (hv:M∣N^d*C z) : ∃n:ℕ,M∣N^n := by
  induction b generalizing z d with
  | zero =>
    have h:z.natDegree=0:=Nat.eq_zero_of_le_zero hd
    have hu:IsUnit (C z:Poly k):= by
      apply IsUnit.map
      rw [Polynomial.eq_C_of_natDegree_eq_zero h] at hz ⊢
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (Polynomial.C_ne_zero.mp hz))
    refine ⟨d,hv.trans ?_⟩
    exact (mul_dvd_mul_left (N^d) (show C z ∣ (1:Poly k) from hu.dvd)).trans (by rw [mul_one])
  | succ b ih =>
    by_cases ht:z.natDegree≤b
    · exact ih hz hb ht hv
    have hx:=ladder_x hp _ hv
    rw [dx_C] at hx
    have hn:=Polynomial.natDegree_derivative_le z
    exact ih (x_nonzero hz (by omega) hb) (by omega) (by omega) hx

theorem missing (hp:M∣N*θ M) (hq:M∣N*dx M) (hs:Solid M) (hm:M≠0)
    (hy:degreeOf 0 M<2130706433) (hx:∀i∈M.support,(M.coeff i).natDegree<2130706433) :
    ∃n:ℕ,M∣N^n := by
  obtain ⟨z,hz,hh,i,hi,_,hv⟩:=head_coeff hp hs hm hy
  exact into_pow hq hz (hv.trans_lt (hx i hi)) hv hh

end Radius
end
section
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
local notation "ct" => Cramer.tube
variable {a r:k} {m n q:ℕ} {E A B R:Poly k}

def bridge : Poly k →+* Poly k := eval₂Hom C ![0,MvPolynomial.X 1,-(2*MvPolynomial.X 0),MvPolynomial.X 3]

theorem bridge_low (a r:k) (hd:degreeOf 2 P=0) :
    bridge (tube a r P)=ct a r P := by
  have he:bridge.comp (tube a r)=eval₂Hom C ![C (pc r)+tick a*MvPolynomial.X 1+tick a^2*MvPolynomial.X 0,
      MvPolynomial.X 1,-(2*MvPolynomial.X 0),MvPolynomial.X 3] := by
    apply MvPolynomial.ringHom_ext
    · intro c;simp [tube,bridge]
    intro i
    fin_cases i <;>simp [tube,bridge,tick]
    linear_combination (C px-C (pc a))^2*MvPolynomial.X 0*two_half (k:=k)
  rw [←RingHom.comp_apply,he]
  conv_lhs => rhs;rw [P.as_sum]
  conv_rhs => rhs;rw [P.as_sum]
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi₂:i 2=0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hi).trans hd.le)
  simp only [Cramer.tube,eval₂Hom_monomial,Fin.prod_univ_four,hi₂,tick]
  all_goals simp [hi₂,Fin.prod_univ_four]

theorem bridge_line (h:tick a^n∣tube a r G) (hh:limited d b l G) (hv:degreeOf 2 G=1) :
    tick a^n∣ct a r G-ct a r (η G)*(MvPolynomial.X 2+2*MvPolynomial.X 0) := by
  obtain ⟨U,V,hg,hu,hv,_⟩:=linear_parts hh hv
  have he:η G=V := by
    rw [hg,map_add,pderiv_mul,hu.deriv,hv.deriv,pderiv_X_self]
    ring
  have hs:=map_dvd bridge h
  have hb:bridge (tick a)=tick a:=by simp [tick,bridge]
  have hx:bridge (tube a r (MvPolynomial.X 2))= -(2*MvPolynomial.X 0) := by simp [tube,bridge]
  have hy:ct a r (MvPolynomial.X 2)=MvPolynomial.X 2:=by simp [Cramer.tube]
  rw [map_pow,hb,hg,map_add,map_mul,map_add,map_mul,bridge_low _ _ hu.free,
    bridge_low _ _ hv.free,hx] at hs
  rw [he,hg,map_add,map_mul,hy]
  convert hs using 1
  ring

end Radius
end
section
set_option maxHeartbeats 210000
set_option maxRecDepth 15000
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
local notation "ct" => Cramer.tube
variable {a r:k} {m n q:ℕ} {E A B R:Poly k}

theorem tube_der (a r:k) (P:Poly k) :
    dx (ct a r P)-2*MvPolynomial.X 0*δ (ct a r P)=ct a r (drift P)-2*MvPolynomial.X 0*ct a r (δ P) := by
  have hz (i:Fin 4) : dx (MvPolynomial.X i:Poly k)=0 := by
    have he:=dx_mul_X (1:Poly k) i
    simpa [show dx (1:Poly k)=0 by rw [←map_one C,dx_C,Polynomial.derivative_one,map_zero]] using he
  have hx (i:Fin 4) : dx (ct a r (MvPolynomial.X i))-2*MvPolynomial.X 0*δ (ct a r (MvPolynomial.X i))=
      ct a r (drift (MvPolynomial.X i))-2*MvPolynomial.X 0*ct a r (δ (MvPolynomial.X i)) := by
    have hm:dx (tick a^2)=2*tick a:=by rw [pow_two,dx_product,tick_time]; ring
    fin_cases i
    · have he:ct a r (MvPolynomial.X 0)=C (pc r)+tick a*MvPolynomial.X 1+tick a^2*MvPolynomial.X 0 := by simp [Cramer.tube,tick]
      have hv:δ (tick a)=0:=by rw [tick,pderiv_C]
      change dx (ct a r (MvPolynomial.X 0))-2*MvPolynomial.X 0*δ (ct a r (MvPolynomial.X 0))=ct a r (drift (MvPolynomial.X 0))-2*MvPolynomial.X 0*ct a r (δ (MvPolynomial.X 0))
      rw [he,dx_add,dx_add,dx_product,dx_product,hm,tick_time]
      simp only [dx_C,Polynomial.derivative_C,map_zero,hz,
        pderiv_mul,map_add,pderiv_C,pderiv_pow,hv]
      simp [drift,Cramer.tube,pderiv_X,Pi.single_apply,hz]
      ring
    all_goals simp [Cramer.tube,drift,hz,pderiv_X,Pi.single_apply]
  induction P using MvPolynomial.induction_on with
  | C c => simp [Cramer.tube,drift,dx_C]
  | add P Q hp hq =>
    have he:drift (P+Q)=drift P+drift Q:=by rw [drift,drift,drift,dx_add,map_add];ring
    rw [he,map_add,map_add,dx_add,map_add,map_add,map_add]
    linear_combination hp+hq
  | mul_X P i hp =>
    simp only [map_mul,dx_product,pderiv_mul,map_add,drift_product]
    linear_combination ct a r (MvPolynomial.X i)*hp + ct a r P*hx i

def rateTime (a r:k) (P:Poly k) := ct a r (drift P)-2*MvPolynomial.X 0*ct a r (δ P)

theorem orbit_time (hp:tick a^n∣ct a r P) :
    tick a^(n+1)∣tick a*rateTime a r P-(n:Poly k)*ct a r P := by
  rw [rateTime,←tube_der]
  have hv:tick a^n ∣ (2*MvPolynomial.X 0:Poly k)*δ (ct a r P):=dvd_mul_of_dvd_right (tick_dvd hp 1) _
  have he:=mul_dvd_mul_left (tick a) hv
  rw [←pow_succ'] at he
  rw [mul_sub,sub_right_comm]
  exact dvd_sub (tick_shift hp) he

end Radius
end
section
set_option maxHeartbeats 240000
set_option maxRecDepth 15000
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
local notation "ct" => Cramer.tube
variable {a r:k} {m n q:ℕ} {E A B R:Poly k}

theorem orbit_jump (h:η G*(E*(drift F+δ F*MvPolynomial.X 2)-F*drift E)=δ F*E*G)
    (he:δ E=0) (a r:k) :
    ct a r (η G)*(ct a r E*rateTime a r F-ct a r F*rateTime a r E)=
      ct a r (δ F)*ct a r E*(ct a r G-ct a r (η G)*(MvPolynomial.X 2+2*MvPolynomial.X 0)) := by
  have hv:=congrArg (ct a r) h
  have hc:ct a r (MvPolynomial.X 2)=MvPolynomial.X 2:=by simp [Cramer.tube]
  simp only [map_add,map_sub,map_mul,hc] at hv
  rw [rateTime,rateTime,he,map_zero]
  linear_combination hv

theorem orbit_pair {a r:k} (h:η G*(E*(drift F+δ F*MvPolynomial.X 2)-F*drift E)=δ F*E*G)
    (he:δ E=0) (hu:tick a^n∣ct a r F) (hw:tick a^m∣ct a r E)
    (hq:tick a^q∣ct a r (η G)) (hp:tick a^(q+1)∣tube a r G)
    (hh:limited d b l G) (hv:degreeOf 2 G=1) :
    tick a^(q+m+n+1)∣((n:Poly k)-m)*ct a r (η G)*ct a r E*ct a r F := by
  have h₁:=mul_dvd_mul (mul_dvd_mul hq hw) (orbit_time hu)
  have h₂:=mul_dvd_mul (mul_dvd_mul hq hu) (orbit_time hw)
  have hu':tick a^(n-1)∣ct a r (δ F):=tube_part hu
  have h₃:=mul_dvd_mul (mul_dvd_mul
    (mul_dvd_mul (dvd_refl (tick a)) hu') hw) (bridge_line hp hh hv)
  rw [←pow_add,←pow_add,←add_assoc] at h₁
  rw [←pow_add,←pow_add,show q+n+(m+1)=q+m+n+1 by omega] at h₂
  rw [←pow_succ',←pow_add,←pow_add] at h₃
  have h₄:tick a^(q+m+n+1)∣_:=dvd_trans (pow_dvd_pow _ (by omega)) h₃
  convert dvd_add (dvd_sub h₂ h₁) h₄ using 1
  linear_combination tick a * orbit_jump h he a r

end Radius
end
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
open Polynomial Koala29.Contact.Syl
variable {K:Type} [Field K] {P Q G J A:K[X][X]} {R:K[X]} {n d r g j:ℕ}
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
private theorem static_order (hu:«X»^r ∣ R) (hv:¬«X»^(r+1)∣R) : ExactAt (C R) r := by
  constructor
  · intro i
    by_cases hi:i=0
    · simpa [hi] using hu
    simp [coeff_C,hi]
  · intro h
    exact hv (by simpa using h 0)

theorem Second.vertical (h:Second P Q A n) (s:Sharp P d) : n≤d := by
  by_contra! he
  have hd := h.coefficient d
  have ha : 0<rise d n := by
    unfold rise
    split_ifs <;> omega
  exact s.top (X_pow_dvd_iff.mp hd 0 ha)

theorem Second.once (h:Second (C R*P) Q A n) (s:Sharp P d)
    (hR:¬«X»^2∣R) : n≤d+2 := by
  by_contra! he
  have hd := h.coefficient d
  have ha : 2≤rise d n := by
    unfold rise
    split_ifs <;> omega
  rw [coeff_C_mul] at hd
  have hh : ¬«X»∣P.coeff d := mt X_dvd_iff.mp s.top
  exact hR ((prime_X.irreducible.isRelPrime_iff_not_dvd.mpr hh).pow_left.dvd_of_dvd_mul_right
    ((pow_dvd_pow «X» ha).trans hd))

theorem Second.factor_cap (h:Second (C R*(G^2*J)) Q A n)
    (hg:ExactAt G g) (hj:ExactAt J j)
    (hr:«X»^r∣R) (ht:¬«X»^(r+1)∣R) :
    n ≤ 2*g+j+r+2 := by
  have hz:ExactAt (C R*(G^2*J)) (2*g+j+r) := by
    rw [add_comm]
    exact (static_order hr ht).mul ((hg.pow 2).mul hj)
  by_contra! he
  apply hz.high
  intro i
  exact (pow_dvd_pow «X» (by omega : 2*g+j+r+1-i≤n-2-i)).trans (h.leading i)


end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Jet
open MvPolynomial Finset Sieve Cubic.Grid.Arc Cubic.Grid.Arc.Tag QuadTaylor.Euler.Simple
open scoped Classical
variable {k:Type} [Field k] {P Q F G:Poly k}
local notation "em" => Cramer.embed k
variable {U V D K Zeta:Four k} {d b l:ℕ}
variable [Infinite k] [CharP k 2130706433]
variable {g:k→Polynomial k} {S T:k→k} {α:Type} {Γ:Finset k} {I:Finset α}
  {site value:α→k}
section
set_option maxHeartbeats 240000
set_option maxRecDepth 15000
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
local notation "ct" => Cramer.tube
variable {a r:k} {m n q:ℕ} {E A B R:Poly k}

structure Touch (a r:k) (F:Poly k) (n:ℕ) : Prop where
  low : tick a^n∣ct a r F
  top : ¬tick a^(n+1)∣ct a r F

theorem Touch.mul (hu:Touch a r F n) (hw:Touch a r E m) : Touch a r (F*E) (n+m) := by
  have hp:Prime (tick a) := (prime_C_iff _).mpr (Polynomial.prime_X_sub_C a)
  constructor
  · rw [map_mul,pow_add];exact mul_dvd_mul hu.low hw.low
  · rw [map_mul]
    exact Koala29.Contact.Syl.exact_product hp hu.low hw.low hu.top hw.top

theorem tight (hn:n<2130706433) (hm:m<2130706433)
    (h:η G*(E*(drift F+δ F*MvPolynomial.X 2)-F*drift E)=δ F*E*G)
    (he:δ E=0) (hu:Touch a r F n) (hw:Touch a r E m)
    (hq:Touch a r (η G) q) (hp:tick a^(q+1)∣tube a r G)
    (hh:limited d b l G) (hv:degreeOf 2 G=1) : n=m := by
  have ht:=orbit_pair h he hu.low hw.low hq.low hp hh hv
  have h₀:(n:k)=(m:k) := by
    by_contra he'
    have hu':IsUnit ((n:Poly k)-m):=by
      have hj:IsUnit ((n:k)-m):=isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr he')
      simpa only [map_sub,map_natCast] using hj.map (C.comp pc : k→+*Poly k)
    apply ((hq.mul hw).mul hu).top
    rw [map_mul,map_mul]
    rw [mul_assoc _ _ (ct a r E),mul_assoc _ _ (ct a r F)] at ht
    exact hu'.dvd_mul_left.mp ht
  have subzero (u v:ℕ) (hu:u<2130706433) (hs:v≤u) (hh:(u:k)=(v:k)) : u=v := by
    by_contra hz
    have he:((u-v:ℕ):k)=0:=by rw [Nat.cast_sub hs,hh,sub_self]
    exact (show u-v<2130706433 by omega).not_ge (Nat.le_of_dvd (by omega)
      ((CharP.cast_eq_zero_iff k 2130706433 _).mp he))
  rcases le_total m n with he|he
  · exact subzero _ _ hn he h₀
  exact (subzero _ _ hm he h₀.symm).symm

end Radius
end
section
set_option maxHeartbeats 290000
set_option maxRecDepth 15000
namespace Radius
local notation "δ" => pderiv (1:Fin 4)
local notation "η" => pderiv (2:Fin 4)
local notation "θ" => pderiv (0:Fin 4)

variable {A B:Four k} {M N W:Poly k}



end Radius
end
end Aster71.Plane.Jet
end
noncomputable section
namespace Aster71.Plane.Cubic.Grid.Arc
section
open Polynomial Koala29.Contact.Syl
variable {K:Type} [Field K] {P Q G J A U:K[X][X]} {R:K[X]} {n d r g j:ℕ}
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
section
theorem Second.early (h:Second P Q A n) (h₁:d+2≤n)
    (h₂:Koala29.Contact.Syl.ordinary («X»*P+«X»*P+C «X»*Q) (d+3)) : («X»:K[X])^2 ∣ P.coeff d := by
  have hb:=h₂ (d+1)
  have hc:=h.low (d+1+1)
  rw [coeff_add,coeff_add,coeff_X_mul,coeff_C_mul] at hb
  rw [coeff_add,coeff_X_mul,coeff_add,coeff_X_mul,coeff_C_mul,coeff_C_mul] at hc
  have hd := dvd_trans (pow_dvd_pow _ (by omega : 2 ≤ d+3-(d+1))) hb
  have he := dvd_trans (pow_dvd_pow _ (by omega : 2 ≤ n+2-(d+1+1))) hc
  convert dvd_sub hd (dvd_sub he (dvd_mul_right («X»^2) (A.coeff (d+1+1)))) using 1
  ring

theorem Second.radial (h:Second (C R*(G^2*J)) (G*J*U) A n)
    (hg:Sharp G g) (hj:Sharp J j)
    (ht:¬«X»^2∣R) (hm:Koala29.Contact.Syl.ordinary («X»*(C R*G)+«X»*(C R*G)+C «X»*U) (g+3)) :
    n ≤ 2*g+j+1 := by
  by_contra! he
  have ha : Koala29.Contact.Syl.ordinary («X»*(C R*(G^2*J))+«X»*(C R*(G^2*J))+C «X»*(G*J*U)) (2*g+j+3) := by
    rw [show 2*g+j+3=g+j+(g+3) by omega]
    convert ordinary_mul (hg.mul hj).low hm using 1
    ring
  have hb := h.early (d:=2*g+j) (by omega) ha
  rw [coeff_C_mul] at hb
  have hh : ¬«X»∣(G^2*J).coeff (2*g+j) := mt X_dvd_iff.mp (((hg.pow 2).mul hj).top)
  exact ht ((prime_X.irreducible.isRelPrime_iff_not_dvd.mpr hh).pow_left.dvd_of_dvd_mul_right hb)

theorem radial_base (hg:Sharp G g) (hr:¬«X»∣R)
    (hm:Koala29.Contact.Syl.ordinary («X»*(C R*G)+«X»*(C R*G)+C «X»*U) (g+2)) (ht:(2:K)≠0) : False := by
  have he:=hm (g+1)
  rw [coeff_add,coeff_add,coeff_X_mul,coeff_C_mul,coeff_C_mul,
    show g+2-(g+1)=1 by omega,pow_one] at he
  have hd:=dvd_sub he (dvd_mul_right «X» (U.coeff (g+1)))
  rw [add_sub_cancel_right,←two_mul] at hd
  have hv:¬(«X»:K[X])∣2 := by rw [X_dvd_iff];simpa using ht
  exact hg.top (X_dvd_iff.mp
    ((prime_X.dvd_or_dvd ((prime_X.dvd_or_dvd hd).resolve_left hv)).resolve_left hr))

end
section
def center (R:K[X]) (G U:K[X][X]) := «X»*(C R*G)+«X»*(C R*G)+C «X»*U

theorem Second.center_limit (h:Second (C R*(G^2*J)) (G*J*U) A n)
    (hg:ExactAt G g) (hj:ExactAt J j)
    (hr:«X»^r∣R) (ht:¬«X»^(r+1)∣R) :
    n ≤ 2*g+j+r+2 ∧ Koala29.Contact.Syl.ordinary (center R G U) (n-(g+j)) := by
  refine ⟨h.factor_cap hg hj hr ht,?_⟩
  by_cases hh:g+j<n
  · by_contra hf
    have hj':=hg.mul hj
    have he:Koala29.Contact.Syl.ordinary (G*J*center R G U) n := by
      unfold center
      convert h.middle using 1
      ring
    rw [ordinary_iff,zoom_mul,show n=g+j+(n-(g+j)) by omega,pow_add] at he
    obtain ⟨m,hm⟩:=ordinary_iff.mp hj'.low
    have hp:Prime (C («X»:K[X])):=prime_C_iff.mpr prime_X
    have hl:¬C «X»∣m := by
      intro hd
      apply hj'.high
      rw [ordinary_iff,pow_succ,hm]
      exact mul_dvd_mul_left _ hd
    rw [hm,mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at he
    exact hf (ordinary_iff.mpr
      ((hp.irreducible.isRelPrime_iff_not_dvd.mpr hl).pow_left.dvd_of_dvd_mul_left he))
  rw [Nat.sub_eq_zero_of_le (by omega)]
  exact ordinary_zero _

theorem center_limit_sharp (h:Second (C R*(G^2*J)) (G*J*U) A n)
    (hg:Sharp G g) (hj:ExactAt J j) (hr:¬«X»∣R) (ht:(2:K)≠0) :
    n ≤ 2*g+j+1 := by
  have hs:Koala29.Contact.Syl.ordinary (center R G U) (n-(g+j)):=(h.center_limit hg.exactAt hj
    (by simp : «X»^0 ∣ R) (by simpa using hr)).2
  by_contra! he
  exact radial_base hg hr (fun i =>
    (pow_dvd_pow «X» (by omega : g+2-i≤n-(g+j)-i)).trans (hs i)) ht

end
end
section
open Polynomial Koala29.Contact.Syl Cramer QuadTaylor.Euler.Simple
variable {k:Type} [Field k] {P:Aster71.Plane.Cramer.Poly k} {K J G R U:Four k} {a b:k} {n:ℕ}
set_option maxHeartbeats 450000
set_option maxRecDepth 6500
def spot (a b:k) : Four k →+* (Frozen k)[X][X] :=
  (moved (Aster71.Plane.Cramer.incl k a) (Aster71.Plane.Cramer.incl k b)).comp (polar k)
def baseX (a b:k) (R:Four k) : (Frozen k)[X] := (spot a b R).coeff 0

theorem spot_degree (a b:k) (B:Four k) : (spot a b B).natDegree = MvPolynomial.degreeOf 1 B := by
  rw [spot,RingHom.comp_apply,moved_def,natDegree_taylor,natDegree_map_eq_of_injective
    (f:=(taylorAlgHom (Aster71.Plane.Cramer.incl k a)).toRingHom) (taylor_injective _),polar_natDegree]

theorem baseX_eq (a b:k) (hR:MvPolynomial.degreeOf 1 R=0) : C (baseX a b R)=spot a b R := by
  exact (eq_C_of_natDegree_eq_zero ((spot_degree a b R).trans hR)).symm

theorem contact_factor [CharP k 2130706433] (hd:MvPolynomial.degreeOf 1 P=2)
    (h₁:rate P 1=K*(G*J)*U) (h₂:rate P 2=K*(G*J)*(G*R))
    (hR:MvPolynomial.degreeOf 1 R=0)
    (h:MvPolynomial.C (Polynomial.X-C a)^n∣tube a b P) :
    Second (C (baseX a b R)*((spot a b G)^2*spot a b (K*J)))
      (spot a b G*spot a b (K*J)*spot a b U) (spot a b (rate P 0)) n := by
  have hl:lead P=rate P 2:=by rw [lead,rate,leadingCoeff,veldeg,hd]
  have ht:=contact_second (α:=a) (r:=b) (μ:=n) hd h
  have hs (B:Four k):moved (Aster71.Plane.Cramer.incl k a) (Aster71.Plane.Cramer.incl k b) (polar k B) = spot a b B:=rfl
  have hr (i:ℕ):(velocity k P).coeff i = rate P i :=rfl
  rw [hs,hs,hs,hr,hr] at ht
  rw [hl,h₁,h₂] at ht
  rw [baseX_eq _ _ hR]
  simp only [map_mul] at ht ⊢
  convert ht using 1 <;> ring

end
section
open Polynomial Koala29.Contact.Syl
variable {K:Type} [Field K] {P Q G J A U:K[X][X]} {R:K[X]} {n d r g j:ℕ}
set_option maxHeartbeats 260000
set_option maxRecDepth 5000
theorem ordinary_tail (hg:ExactAt G g) (hh:Koala29.Contact.Syl.ordinary (G*J) n) :
    Koala29.Contact.Syl.ordinary J (n-g) := by
  by_cases hn:g<n
  · rw [ordinary_iff,zoom_mul,show n=g+(n-g) by omega,pow_add] at hh
    obtain ⟨m,hm⟩:=ordinary_iff.mp hg.low
    have hp:Prime (C («X»:K[X])):=prime_C_iff.mpr prime_X
    have hl:¬C «X»∣m := by
      intro hd
      apply hg.high
      rw [ordinary_iff,pow_succ,hm]
      exact mul_dvd_mul_left _ hd
    rw [hm,mul_assoc,mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at hh
    exact ordinary_iff.mpr
      ((hp.irreducible.isRelPrime_iff_not_dvd.mpr hl).pow_left.dvd_of_dvd_mul_left hh)
  rw [Nat.sub_eq_zero_of_le (by omega)]
  exact ordinary_zero _

theorem sharp_part (hg:ExactAt G g) (hp:Sharp P n) (hd:G∣P) : Sharp G g := by
  obtain ⟨J,rfl⟩:=hd
  refine ⟨hg.low,?_⟩
  intro hz
  have hh:«X»^(g+1)∣fiber G := by
    rw [X_pow_dvd_iff]
    intro i hi
    rcases Nat.lt_or_eq_of_le (show i≤g by omega) with h|h
    · exact X_pow_dvd_iff.mp (ordinary_fiber hg.low) i h
    rw [h,fiber_coeff,hz]
  have hv:=mul_dvd_mul hh (ordinary_fiber (ordinary_tail hg hp.low))
  rw [←fiber_mul,←pow_add] at hv
  have h:=X_pow_dvd_iff.mp hv n (by omega)
  exact hp.top ((fiber_coeff _).symm.trans h)

theorem sharp_support (hg:ExactAt G g) (hf:¬C «X»∣G) (hp:Sharp P n)
    (he:R≠0) (hd:G∣P^d*C R) : Sharp G g := by
  have hh:FiniteMultiplicity «X» R := by
    refine ⟨R.natDegree,fun hv => ?_⟩
    have hk:=natDegree_le_of_dvd hv he
    rw [natDegree_X_pow] at hk
    omega
  obtain ⟨v,hv,hv'⟩:=hh.exists_eq_pow_mul_and_not_dvd
  rw [hv,map_mul,map_pow,mul_left_comm] at hd
  have ha:G∣P^d*C v :=
    (((prime_C_iff.mpr prime_X).irreducible.isRelPrime_iff_not_dvd.mpr hf).symm.pow_right
      ).dvd_of_dvd_mul_left hd
  have hs:Sharp (C v) 0:=by
    refine ⟨ordinary_zero _,?_⟩
    rw [coeff_C_zero]
    exact mt X_dvd_iff.mpr hv'
  exact sharp_part hg ((hp.pow d).mul hs) ha

end
section
open Polynomial Koala29.Contact.Syl Cramer QuadTaylor.Euler.Simple
variable {k:Type} [Field k] {P:Aster71.Plane.Cramer.Poly k} {K J G R U:Four k} {a b:k} {n:ℕ}
section
open Aster71.Plane.Jet.Radius
set_option maxHeartbeats 450000
set_option maxRecDepth 6500
def chartAt (a b:k) : Cramer.Poly k →+* (Frozen k)[X][X] :=
  (spot a b).comp (atSpeed (RingHom.id k) 0)

theorem chartAt_embed (a b:k) (A:Four k) :
    chartAt a b (embed k A)=spot a b A := by
  simp only [chartAt,RingHom.comp_apply,speed_embed,MvPolynomial.map_id]

theorem chartAt_base (a b:k) (z:k[X]) :
    chartAt a b (MvPolynomial.C z)=C (taylor (Aster71.Plane.Cramer.incl k a) (z.map (Aster71.Plane.Cramer.incl k))) := by
  have he:(polar k).comp (Aster71.Plane.Cramer.base k)=C.comp (mapRingHom (Aster71.Plane.Cramer.incl k)) := by
    apply Polynomial.ringHom_ext
    · intro d;simp [polar,Aster71.Plane.Cramer.base]
    simp [polar,Aster71.Plane.Cramer.base]
  rw [←embed_base,chartAt_embed,spot,RingHom.comp_apply,
    ←RingHom.comp_apply (polar k) (Aster71.Plane.Cramer.base k),he,RingHom.comp_apply,moved_cast]
  rfl

theorem chartAt_support [CharP k 2130706433] [Infinite k] {M N:Cramer.Poly k}
    (hp:M∣N*MvPolynomial.pderiv 0 M)
    (hm:Solid M) (ht:M≠0) (hb:MvPolynomial.degreeOf 0 M<2130706433) (a b:k) :
    ∃ R:(Frozen k)[X],R≠0 ∧ chartAt a b M∣chartAt a b N^MvPolynomial.degreeOf 0 M*C R := by
  obtain ⟨z,hz,hd,_⟩:=head_coeff hp hm ht hb
  have h:=map_dvd (chartAt a b) hd
  rw [map_mul,map_pow,chartAt_base] at h
  refine ⟨_,?_,h⟩
  intro he
  apply hz
  apply Polynomial.map_injective (Aster71.Plane.Cramer.incl k) (Aster71.Plane.Cramer.incl k).injective
  apply taylor_injective (Aster71.Plane.Cramer.incl k a)
  simpa using he


end
section
open Aster71.Plane.Jet.Radius Tag
variable [CharP k 2130706433] [Infinite k]
variable {N:Cramer.Poly k} {D:Four k} {g j r q:ℕ}
set_option maxHeartbeats 450000
set_option maxRecDepth 6500
private theorem split_dvd {E:Type} [Field E] {A B C₀:E[X][X]}
    (h:¬C Polynomial.X∣A*B*C₀) : ¬C Polynomial.X∣A ∧ ¬C Polynomial.X∣B ∧ ¬C Polynomial.X∣C₀ := by
  exact ⟨fun hv=>h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hv B) C₀),
    fun hv=>h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hv A) C₀),
    fun hv=>h (dvd_mul_of_dvd_right hv _)⟩


end
end
end Aster71.Plane.Cubic.Grid.Arc
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens.Sieve.River
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ j n s R N a m : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ Δ : Finset ι} {g : ι → Polynomial k} {S T : ι→k}
  {I : Finset κ} {site value : κ→k} {F : Poly k} {μ : κ → ℕ}
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open Cubic.Grid.Arc (track)
variable {P Q : Four k}
section
variable {β H : Four k}
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
def adjust (a B j L : ℕ) : ℕ :=
  a * (j*(2*B-j+1)/2) * (2*L+1)

theorem adjust_succ (a B L : ℕ) (hj : j+1≤B) :
    adjust a B (j+1) L = adjust a B j L + a*(B-j)*(2*L+1) := by
  have hi : (j+1)*(2*B-(j+1)+1) = j*(2*B-j+1) + (B-j)*2 := by
    have h₁ : 2*B-(j+1)+1 = (B-j)+B := by omega
    have h₂ : 2*B-j+1 = (B-j)+B+1 := by omega
    rw [h₁,h₂]
    conv_rhs => rhs;rw [mul_two]
    have h₃ : (B-j)+j=B := by omega
    rw [show (B-j)+B = (B-j)+((B-j)+j) by rw [h₃]]
    ring
  unfold adjust
  rw [hi,Nat.add_mul_div_right _ _ (by decide : 0<2)]
  ring

theorem certify (hc : Chart Γ g S T P Q a) (hp : Pure Q β H N a)
    (hcop : IsRelPrime P Q) (hQ : Q≠0) (hd : 2*B+a ≤ D) (hb : 1≤B)
    (hl : 1≤L) (h : Data Γ g S T I site value (law P Q) (a+2) 1 N μ) (hj : j≤B) :
    ∃ Δ⊆Γ, Δ.card ≤ gap (a+2) 1 D B L + adjust a B j L ∧
      ∃ W : Deck k ι, detects Γ Δ W ∧
        (∀ G : Poly k, limited (D+j*a) (B-j) L G → see g S T G∈W) ∧
        ∀ G : Poly k, limited D B L G →
          (fun z => valAt g S T H z^j * see g S T G z)∈W := by
  induction j with
  | zero =>
    obtain ⟨Δ,hΔ,hk,_,ht⟩ := h.picked (D:=D) (B:=B) (L:=L)
      ⟨by omega,by omega,hl,by omega,by omega⟩
    refine ⟨Δ,hΔ,by simpa [adjust] using hk,LinearMap.range (view g S T D B L),?_,?_,?_⟩
    · rintro _ ⟨f,rfl⟩
      exact ht _ (pack_support f)
    · intro G hG
      exact view_mem g S T (by simpa using hG)
    · intro G hG
      simp only [pow_zero,one_mul]
      exact view_mem g S T hG
  | succ j ih =>
    obtain ⟨Δ,hΔ,hk,W,hw,hs,ht⟩ := ih (by omega)
    have hs' : ∀ G : Poly k, limited (D+j*a) (B-(j+1)+1) L G → see g S T G ∈ W := by
      rw [show B-(j+1)+1 = B-j by omega]
      exact hs
    obtain ⟨Θ,hΘ,hm,hc'⟩ := jump hc hp hcop hQ (by omega) hw hΔ hs'
    refine ⟨Θ,hΘ,?_,_,hc',?_,?_⟩
    · rw [adjust_succ a B L hj,←add_assoc]
      rw [show B-(j+1)+1 = B-j by omega] at hm
      exact hm.trans (Nat.add_le_add_right hk _)
    · intro G hG
      rw [Nat.succ_mul,←add_assoc] at hG
      exact Submodule.mem_sup_right (view_mem g S T hG)
    · intro G hG
      apply Submodule.mem_sup_left
      apply Submodule.mem_sup_left
      refine ⟨_,ht G hG,?_⟩
      funext z
      change valAt g S T H z*(valAt g S T H z^j*see g S T G z) =
        valAt g S T H z^(j+1)*see g S T G z
      ring

end
section
variable {β H : Four k} {J : ℕ}
section
variable {U : Type} [CommRing U] {φ : Four k →+* U}
variable {V : Type} [AddCommGroup V] [Module k V] {b : V →ₗ[k] Four k} {ℓ : ℕ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
def multiply (β : Four k) (J : ℕ) (b : V →ₗ[k] Four k) : V →ₗ[k] Four k where
  toFun x := β^J * b x
  map_add' := by intros;simp [mul_add]
  map_smul' := by intros;simp [mul_smul_comm]

theorem Pure.unit (h : Pure Q β H N a) (hh : IsUnit (φ (pderiv 1 Q))) :
    IsUnit (φ β) := by
  have hz : pderiv 1 β=0 :=
    pderiv_eq_zero_of_notMem_vars (fun hm => mem_vars_iff_degreeOf_ne_zero.mp hm h.zero)
  rw [h.fact,pderiv_mul,hz,zero_mul,zero_add,map_mul] at hh
  exact isUnit_of_mul_isUnit_left hh

theorem Section.elevate (ha : Section φ b a (L-J) (2*N))
    (h : Pure Q β H N a) (hh : IsUnit (φ (pderiv 1 Q))) (hl : J≤L) :
    Section φ (multiply β J b) a L ((2+2*J)*N) := by
  constructor
  · intro x hx
    change φ (β^J*b x)=0 at hx
    rw [map_mul,map_pow] at hx
    exact ha.inj x (((h.unit hh).pow J).mul_right_eq_zero.mp hx)
  · intro x
    refine (degreeOf_mul_le ..).trans ((Nat.add_le_add ((degreeOf_pow_le ..).trans
      (Nat.mul_le_mul_left J h.short)) (ha.xs x)).trans ?_)
    exact le_of_eq (by ring)
  · intro x
    refine (degreeOf_mul_le ..).trans ((Nat.add_le_add ((degreeOf_pow_le ..).trans
      (Nat.mul_le_mul_left J h.zero.le)) (ha.ys x)).trans ?_)
    simp
  · intro x
    refine (degreeOf_mul_le ..).trans ((Nat.add_le_add ((degreeOf_pow_le ..).trans
      (Nat.mul_le_mul_left J h.narrow.1)) (ha.ls x)).trans ?_)
    omega
  · intro x
    refine (degreeOf_mul_le ..).trans ((Nat.add_le_add ((degreeOf_pow_le ..).trans
      (Nat.mul_le_mul_left J h.narrow.2)) (ha.rs x)).trans ?_)
    omega

theorem multiply_plate (f : Fin ℓ → V) :
    staves (multiply β J b) ℓ f = (embed k β)^J * staves b ℓ f := by
  simp only [staves,multiply,LinearMap.coe_mk,AddHom.coe_mk,map_mul,map_pow,
    Finset.mul_sum,mul_assoc]

def Tight (g : ι→Polynomial k) (S T : ι→k) (Q β : Four k) (a D B L j J : ℕ)
    (I : Finset κ) (site : κ→k) (s : ℕ) (E : Space Γ k) : Prop :=
  ∀ f∈E, ∃ G : Poly k, limited (D+j*a) (B-j) (L-J+j) G ∧
    ∀ z:↥Γ, valAt g S T Q z.val^j*(mesh I site s*f z) =
      valAt g S T β z.val^J * see g S T G z.val

def Thin (P Q β : Four k) (a D B L j J : ℕ) (I : Finset κ)
    (site : κ→k) (n s : ℕ) (G : Poly k) : Prop :=
  ∃ W : Poly k, limited (D+j*a) (B-j) (L-J+j) W ∧
    piece P Q (mesh I site s * mesh I site n) j G = (embed k β)^J * W

end
section
variable [CharP k 2130706433]
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
theorem Supply.layer_thin (hs : Supply P Q (mesh I site s * mesh I site n) a (L-J) N m)
    (hc : Chart Γ g S T P Q a) (h : Pure Q β H N a)
    (hd : 2*B+a≤D) (hL : J≤L) (hJ : 2*J+1≤B)
    (hr : N*D + I.card*n ≤ R)
    (hu : ∀ z∈Γ,(g z).natDegree ≤ N)
    (hj : 1≤j) (hj' : 2*j+1≤B) (hB : B≤2130706433) :
    ∃ W : Submodule k (Poly k), Module.Finite k W ∧
      (B-2*j)*(m*(L-J+1)^2)≤finrank k W ∧
      ∀ G∈W,Step Γ g S T P Q a D B L R j I site n s G ∧
        Thin P Q β a D B L j J I site n s G := by
  obtain ⟨U,hi,φ,hp,hq,hb,hx,V,hv,hm,hf,hl,b,ha⟩:=hs
  let ℓ := B-2*j
  have h₀ : a+(ℓ-1)+3+2*J≤D := by unfold ℓ;omega
  have h₁ : n*I.card+((2+2*J)*N+N*(a+(ℓ-1)))+N≤R := by
    have h₂:=Nat.mul_le_mul_left N h₀
    rw [show N*(a+(ℓ-1)+3+2*J) = (2+2*J)*N+N*(a+(ℓ-1))+N by ring] at h₂
    rw [mul_comm n]
    omega
  have hl' := ha.elevate h hb hL
  refine ⟨LinearMap.range (staves (multiply β J b) ℓ),inferInstance,?_,?_⟩
  · rw [LinearMap.finrank_range_of_inj (staves_injective hl'.inj ℓ),
      Module.finrank_pi_fintype k (M:=fun _ : Fin ℓ => V),sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    exact Nat.mul_le_mul_left _ hl
  rintro _ ⟨f,rfl⟩
  have hsize : a+2*(ℓ-1)≤D-(j+2) := by unfold ℓ;omega
  refine ⟨⟨hj',extend (hl'.size f) hsize (by unfold ℓ;omega) le_rfl,?_,
    code_free hc.toShape hp hq hb hx hl'.inj (by omega) f⟩,?_⟩
  · intro z
    exact (Nat.add_le_add (Nat.add_le_add_left (hl'.weight f z.val (hu _ z.property)) _)
      (hu _ z.property)).trans h₁
  refine ⟨piece P Q (mesh I site s * mesh I site n) j (staves b ℓ f),?_,?_⟩
  · unfold piece
    refine extend (times (times (scalar _) (ha.size f)) (hc.slope_height j)) ?_ ?_ ?_
    · rw [Nat.mul_add, Nat.mul_one]; omega
    · unfold ℓ;omega
    · omega
  rw [multiply_plate]
  unfold piece
  ring

end
end
section
variable {β H : Four k} {J₀ : ℕ} {E : Space Γ k}
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
private theorem both {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    [Module.Finite k M] [Module.Finite k N] :
    finrank k (M × N) = finrank k M+finrank k N := Module.finrank_prod
private theorem inj' {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
    (J : M →ₗ[k] N) (h : ∀ f,J f=0 → f=0) : Function.Injective J :=
  (injective_iff_map_eq_zero J).mpr h

theorem advance_thin (hc : Chart Γ g S T P Q a) (hd : 2*B≤D)
    (ht : Cuts Γ g S T (law P Q) (D+(j+1)*a) B (L+(j+1)))
    (h : legal g S T Q a D B L R j I site n s E) [Module.Finite k E]
    (hT : Tight g S T Q β a D B L j J₀ I site s E)
    {V : Submodule k (Poly k)} [Module.Finite k V]
    (hv : ∀ H∈V, Step Γ g S T P Q a D B L R (j+1) I site n s H ∧
      Thin P Q β a D B L (j+1) J₀ I site n s H) :
    ∃ E' : Space Γ k, Module.Finite k E' ∧ finrank k E+finrank k V=finrank k E' ∧
      legal g S T Q a D B L R (j+1) I site n s E' ∧ Tight g S T Q β a D B L (j+1) J₀ I site s E' := by
  let M := extra (Γ:=Γ) g (mesh I site n) (j+1) S T
  let J : (E × V) →ₗ[k] (↥Γ → Polynomial k) :=
    { toFun f := f.1.val + M f.2.val
      map_add' := by intros;simp;abel
      map_smul' := by intros;simp [smul_add] }
  have hi : Function.Injective J := by
    refine inj' (k:=k) (M:=E × V) (N:=↥Γ→Polynomial k) J ?_
    intro f hf
    have hx : f.1.val + M f.2.val = 0 := hf
    have hz : f.2.val=0 := detach hc hd ht h (hv _ f.2.property).1 f.1.property
      (G:=0) (by simp [limited]) (by
        intro z
        change mesh I site s*(f.1.val+M f.2.val) z=_
        rw [hx];simp [see])
    simp only [hz,map_zero,add_zero] at hx
    exact Prod.ext (Subtype.ext hx) (Subtype.ext hz)
  refine ⟨LinearMap.range J,inferInstance,?_,⟨?_,?_⟩,?_⟩
  · rw [LinearMap.finrank_range_of_inj hi]
    exact (both (k:=k) (M:=E) (N:=V)).symm
  · rintro _ ⟨⟨f,H⟩,rfl⟩
    obtain ⟨hh,U,hU,hu⟩ := h.1 _ f.property
    let T₀ := piece P Q (mesh I site s * mesh I site n) (j+1) H.val
    have hb:=(hv _ H.property).1
    have ho:=hb.order
    have he : limited (D+(j+1)*a) (B-(j+1)) (L+(j+1)) T₀ := hb.piece_fit hc hd
    have hx (z : ↥Γ) : valAt g S T Q z.val^(j+1)*(mesh I site s*M H.val z)=see g S T T₀ z.val :=
      eval_extra hc H.val (j+1) z
    have hut : limited (D+j*a) (B-(j+1)+1) (L+j) U := by
      rwa [show B-(j+1)+1=B-j by omega]
    obtain ⟨U',hu',ev⟩ := hc.trade (by omega) hut
    refine ⟨?_,U' + T₀,?_,?_⟩
    · intro z
      have hp:=hb.small z
      exact ⟨(Polynomial.natDegree_add_le ..).trans (max_le (hh z).1 hp.1),
        dvd_add (hh z).2 hp.2⟩
    · exact plus (extend hu' (by rw [Nat.succ_mul];omega) le_rfl (by omega)) he
    intro z
    change _ * (mesh I site s * (f.val + M H.val) z) = _
    rw [Pi.add_apply,mul_add,mul_add,hx,show see g S T (U'+T₀) z.val=see g S T U' z.val+
      see g S T T₀ z.val from map_add _ _ _,←ev _ z.property,←hu,pow_succ]
    ring
  · rintro _ ⟨⟨f,H⟩,rfl⟩ G hG he
    have hz := detach hc hd ht h (hv _ H.property).1 f.property hG he
    change f.val+M H.val=0
    change ∀ z:↥Γ,mesh I site s*(f.val+M H.val) z=_ at he
    rw [hz,map_zero,add_zero] at he ⊢
    exact h.2 f.val f.property G hG he

  rintro _ ⟨⟨f,H⟩,rfl⟩
  obtain ⟨U,hU,hu⟩ := hT _ f.property
  obtain ⟨T₀,hT₀,hPiece⟩ := (hv _ H.property).2
  have ho := (hv _ H.property).1.order
  have hut : limited (D+j*a) (B-(j+1)+1) (L-J₀+j) U := by
    rwa [show B-(j+1)+1=B-j by omega]
  obtain ⟨U',hu',ev⟩ := hc.trade (by omega) hut
  refine ⟨U'+T₀,plus (extend hu' (by rw [Nat.succ_mul];omega) le_rfl (by omega)) hT₀,?_⟩
  intro z
  have hx : valAt g S T Q z.val^(j+1)*(mesh I site s*M H.val z)=
      see g S T (piece P Q (mesh I site s * mesh I site n) (j+1) H.val) z.val :=
    eval_extra hc H.val (j+1) z
  have hv' : see g S T ((embed k β)^J₀ * T₀) z.val =
      valAt g S T β z.val^J₀ * see g S T T₀ z.val := by
    simp [see,map_mul,map_pow,eval_embed,valAt]
  rw [hPiece,hv'] at hx
  change _ * (mesh I site s * (f.val + M H.val) z) = _
  rw [Pi.add_apply,mul_add,mul_add,hx,show see g S T (U'+T₀) z.val=see g S T U' z.val+
    see g S T T₀ z.val from map_add _ _ _,←ev _ z.property,pow_succ]
  rw [mul_comm (valAt g S T Q z.val ^ j),mul_assoc,hu]
  ring

end
section
variable {J : ℕ} {β H : Four k} [CharP k 2130706433]
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
theorem Supply.reserve (hs : Supply P Q (mesh I site s * mesh I site n) a (L-J) N m)
    (hc : Chart Γ g S T P Q a)
    (hp : Pure Q β H N a) (hl : J+1≤L) (hJ : 2*J+1≤B) (hd : 2*B+a≤D)
    (hr : N*D + I.card*n ≤ R)
    (hu : ∀ z∈Γ,(g z).natDegree ≤ N)
    (hj : 2*j+1≤B) (hB : B≤2130706433)
    (ht : Cuts Γ g S T (law P Q) (D+j*a) B (L+j)) :
    ∃ E : Space Γ k, Module.Finite k E ∧
      j*(B-j-1)*(m*(L-J+1)^2)≤finrank k E ∧ legal g S T Q a D B L R j I site n s E ∧
        Tight g S T Q β a D B L j J I site s E := by
  induction j with
  | zero =>
    refine ⟨⊥,inferInstance,by simp,base_frame,?_⟩
    intro f hf
    rw [Submodule.mem_bot] at hf
    subst f
    exact ⟨0,by simp [limited],by simp [see]⟩
  | succ j ih =>
    have ht' : Cuts Γ g S T (law P Q) (D+j*a) B (L+j) := by
      intro G hg
      exact ht G (extend hg (by rw [Nat.succ_mul];omega) le_rfl (by omega))
    obtain ⟨E,hE,he,hh,he'⟩:=ih (by omega) ht'
    obtain ⟨V,hv,hl',hV⟩:=hs.layer_thin hc hp hd (by omega) hJ hr hu (by omega : 1≤j+1) hj hB
    letI : Module.Finite k E := hE
    letI : Module.Finite k V := hv
    obtain ⟨E',hf,ha,h'⟩:=advance_thin hc (by omega) ht hh he' hV
    refine ⟨E',hf,?_,h'⟩
    rw [←ha]
    have hnum : (j+1)*(B-(j+1)-1) = j*(B-j-1)+(B-2*(j+1)) := by
      have hx : B-j-1=B-(j+1)-1+1 := by omega
      rw [hx,mul_add,add_mul]
      omega
    rw [hnum,add_mul]
    exact Nat.add_le_add he hl'

theorem Supply.pureCurrent (hs : Supply P Q (mesh I site s * mesh I site n) a (L-J) N m)
    (hc : Chart Γ g S T P Q a) (hp : Pure Q β H N a) (hcop : IsRelPrime P Q) (hQ : Q≠0)
    (h : Data Γ g S T I site value (law P Q) (a+2) 1 N μ)
    (hd : 2*B+a≤D) (hl : J+1≤L) (hr : N*D + I.card*n ≤ R)
    (hj : 2*J+1≤B) (hB : B≤2130706433)
    (ht : Cuts Γ g S T (law P Q) (D+J*a) B (L+J)) :
    Current Γ g S T I site value D B L n s R (J*(B-J-1)*(m*(L-J+1)^2))
      (gap (a+2) 1 D B L + adjust a B J L) := by
  obtain ⟨E,hE,he,hh,hT⟩ := hs.reserve hc hp hl hj hd hr h.height hj hB ht
  obtain ⟨Δ,hΔ,hk,W,hw,hs1,hs0⟩ := certify (L:=L) hc hp hcop hQ hd (by omega) (by omega) h (by omega : J≤B)
  refine ⟨Δ,hΔ,hk,E,hE,he,?_,?_⟩
  · intro f hf z
    have hx := (hh.1 _ hf).1 z
    exact ⟨hx.1,fun i hi _ => (mesh_div hi n).trans hx.2⟩
  intro h₀ f hf G hG hΔeq
  obtain ⟨U,hU,hu⟩:=hT _ hf
  rw [Nat.sub_add_cancel (by omega : J≤L)] at hU
  have huv (z:↥Γ) : valAt g S T H z.val^J*(mesh I site s*f z)=see g S T U z.val := by
    have hn := hc.ne _ z.property
    have ht : valAt g S T Q z.val = valAt g S T β z.val * valAt g S T H z.val := by
      unfold valAt
      rw [hp.fact,map_mul]
    rw [ht] at hn
    apply mul_left_cancel₀ (pow_ne_zero J (left_ne_zero_of_mul hn))
    have eq := hu z
    rw [ht,mul_pow,mul_assoc] at eq
    exact eq
  have hz := hw _ (W.sub_mem (hs1 _ hU) (hs0 _ hG)) (by
    intro z hz
    change see g S T U z - valAt g S T H z ^ J * see g S T G z = 0
    rw [←huv ⟨z,h₀ hz⟩,hΔeq ⟨z,hz⟩,sub_self])
  have ha (z:↥Γ): mesh I site s*f z=see g S T G z.val := by
    have hn := hc.ne _ z.property
    unfold valAt at hn
    rw [hp.fact,map_mul] at hn
    apply mul_left_cancel₀ (pow_ne_zero J (right_ne_zero_of_mul hn))
    exact (huv z).trans (sub_eq_zero.mp (hz _ z.property))
  have hf' := hh.2 f hf G hG ha
  refine ⟨hf',fun z hz => ?_⟩
  have eh : mesh I site s * f ⟨z,hz⟩=see g S T G z := ha ⟨z,hz⟩
  rw [←eh,hf',Pi.zero_apply,mul_zero]

end
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
def Rich (I : Finset κ) (μ : κ → ℕ) (H δ D B L n gain loss : ℕ) : Prop :=
  H*size (D-δ) (B-1) (L-1) + 132162*weight (D-δ) (B-1) (L-1) +
    n*178305*(size D B L - size (D-δ) (B-1) (L-1)) + gain ≤
    132162*weight D B L + (∑i∈I, fee δ D B L n (μ i)) + loss

theorem rich (h : Data Γ g S T I site value F δ 1 132162 μ)
    (w : Room δ 1 D B L) (ho : 2*B≤D) (hi : 2*(B-1)≤D-δ)
    (hc : Cuts Γ g S T F (D+D) B L)
    (hit : ∀z∈Γ,178305 ≤ (I.filter (fun i => (g z).eval (site i)=value i)).card)
    (hμ : ∀i∈I,μ i≤n) (ha : 178305≤I.card)
    {gain extra : ℕ}
    (hs : Current Γ g S T I site value D B L n D
      (132162*D+altitude 132162 F+I.card*n) gain (gap δ 1 D B L + extra)) :
    Rich I μ (altitude 132162 F) δ D B L n gain
      (extra*(132162*D+altitude 132162 F+I.card*n+1-n*178305)) := by
  have hh := h.river w hc hit n D ha hs (loss:=extra*(132162*D+altitude 132162 F+I.card*n+1-n*178305))
    (by rw [Nat.add_sub_cancel_left])
  have hr := Finset.sum_le_sum (s:=I) (fun i h' => h.rebate w ho hi le_rfl n (μ i) (hμ i h'))
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul] at hr hh
  rw [add_mul,mul_comm D I.card] at hh
  simp only [←mul_assoc] at hr
  unfold Rich
  rw [←size_eq hi,←size_eq ho,←weight_eq hi,←weight_eq ho]
  unfold gap at *
  omega


end
end Aster71.Plane.Cramer.Lens.Sieve.River
end
noncomputable section
namespace Aster71.Plane.Cramer.Tensor
section
open Polynomial Finset Koala29.Contact.Syl
variable {K : Type} [Field K] {P Q : K[X][X]} {e u w t c : ℕ}
    {U V : K[X]} {a b : K}
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
def crest (u : ℕ) : ℕ :=
  match u with
  | 2 => 7
  | 3 => 19
  | 4 => 35
  | 5 => 59
  | 6 => 83
  | 7 => 115
  | _ => 0

private theorem crest_free (hu : u≤7) (p : Prop) [Decidable p] :
    (crest u+3-(0+(if p then 7 else 0)))/4 ≤ ridge 10 u-(0+(if p then 3 else 0)) := by
  by_cases hp : p <;> simp only [hp,if_true,if_false] <;> interval_cases u <;> decide +kernel

private theorem crest_fixed (hu : u≤7) (ht : t≠0) :
    (crest u+3-(35*t+0))/4 ≤ ridge 8 u-(8*t+0) := by
  by_cases hh : t≤3
  · interval_cases t
    · contradiction
    all_goals interval_cases u <;> decide +kernel
  have hb : crest u ≤ 115 := by interval_cases u <;> decide +kernel
  omega

theorem local_crest (hu : u≤7)
    (hU : U≠0) (hd : P.natDegree=5) (hf : P.IsPrimitive)
    (ho : Koala29.Contact.Syl.ordinary (moved a b (C U * P)) (u-1)) (hv : vertical_order (moved a b (C U * P)) u) :
    («X» : K[X])^((crest u+3-(35*U.rootMultiplicity a+(if eligible P U a b u then 7 else 0)))/4) ∣
      polarDisc 5 (moved a b P) := by
  by_cases hz : U.rootMultiplicity a=0
  · refine dvd_trans (pow_dvd_pow _ ?_) (local_ridge (e:=4) (c:=10) Dp hu hU hd hf ho hv)
    rw [hz,mul_zero,mul_zero]
    exact crest_free hu _
  refine dvd_trans (pow_dvd_pow _ ?_) (local_ridge (e:=4) (c:=8) Dp hu hU hd hf ho hv)
  have hq : ¬eligible P U a b u := fun h => hz h.1
  rw [if_neg hq,if_neg hq]
  exact crest_fixed hu hz

variable {ι : Type*} {I : Finset ι} {site value : ι → K} {μ : ι → ℕ} {N z : ℕ}

theorem crest_total
    (hU : U≠0) (hd : P.natDegree=5) (hf : P.IsPrimitive)
    (he : ((5:ℕ):K)≠0) (hw : weighted P N ((5)*N+z))
    (hn : polarDisc (5) P ≠ 0) (hi : Set.InjOn site ↑I)
    (hm : ∀ i∈I, μ i≤7 ∧ Koala29.Contact.Syl.ordinary (moved (site i) (value i) (C U * P)) (μ i-1) ∧
      vertical_order (moved (site i) (value i) (C U * P)) (μ i)) :
    (∑ i∈I,crest (μ i)) ≤ 4*(4*(5*N+2*z)) +
      35*(∑ i∈I,U.rootMultiplicity (site i)) +
      7*(I.filter fun i => eligible P U (site i) (value i) (μ i)).card := by
  let r (i : ι) := crest (μ i)
  let s (i : ι) := 35*U.rootMultiplicity (site i)
  let t (i : ι) := if eligible P U (site i) (value i) (μ i) then 7 else 0
  let d (i : ι) := (r i+3-(s i+t i))/4
  have hx : ∑ i∈I,d i ≤ 4*(5*N+2*z) := by
    refine (charge_length hn hi ?_).trans (polarDisc_height (e:=4) hw)
    intro i h
    obtain ⟨hu,ho,hv⟩ := hm i h
    rw [← xd_taylor,← polarDisc_moved (site i) (value i) hd he]
    exact local_crest hu hU hd hf ho hv
  have hs : ∑ i∈I,s i = 35*(∑ i∈I,U.rootMultiplicity (site i)) := by
    rw [mul_sum]
  have ht : ∑ i∈I,t i = 7*(I.filter fun i => eligible P U (site i) (value i) (μ i)).card := by
    unfold t
    rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
  rw [← hs,← ht]
  refine le_trans ?_ (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hx) _) _)
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold d r;omega

end
section
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Koala29.Contact.Syl
variable {k : Type} [Field k] {P₀ : k[X][X]} {d e c N : ℕ}
    {U : (Frozen k)[X]} {X₀ F : k[X]} {A B : MvPolynomial (Fin 4) k}
    {ι : Type*} {I : Finset ι} {site value : ι → k} {μ : ι → ℕ}
open scoped Classical
open QuadTaylor.Singular.Fine.Arrow.Origin
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
theorem protected_crest [Infinite k] (N : ℕ)
    (he : ((5:ℕ):Frozen k)≠0)
    (hp : (fixedPlane k P₀).natDegree=5)
    (hf : (fixedPlane k P₀).IsPrimitive) (ha : (polar k A).natDegree≤d)
    (h : MvPolynomial.degreeOf 2 A ≤ 1) (hb : MvPolynomial.degreeOf 2 B ≤ 1)
    (hB : polar k B=C U*fixedPlane k P₀)
    (hn : IsRelPrime (fixedPlane k P₀) (angular k A B 5))
    (hd : polarDisc 5 (fixedPlane k P₀)≠0)
    (hr : resultant (fixedPlane k P₀) (polar k A) 5 d ≠ 0)
    (hk : resultant (fixedPlane k P₀) (fixedPlane k P₀).derivative 5 (5-1) ≠ 0)
    (hx : X₀≠0) (hF : U≠0)
    (hi : Set.InjOn site ↑I) (hs : I.card≤2*N)
    (hμ : ∀i∈I, μ i ≤ 7)
    (ht : ∀i∈I,MvPolynomial.C («X»-C (site i))^(μ i) ∣ tube (site i) (value i) (law A B)) :
    let P := fixedPlane k P₀
    let «Z» := U
    let H := altitude N (law A B)
    ∃ q : (Frozen k)[X], q≠0 ∧ q∣resultant P (polar k A) 5 d ∧
      IsCoprime P.leadingCoeff q ∧ IsCoprime (resultant P P.derivative 5 (5-1)) q ∧
      IsCoprime «Z» q ∧ IsCoprime (X₀.map (Aster71.Plane.Cramer.incl k)) q ∧
      (∑ i∈I,crest (μ i)) + 35*(6*N) ≤
      80*N+35*H+7*min q.natDegree (2*N) := by
  obtain ⟨F,V,rfl,hV⟩ := extract_constants U hF
  obtain ⟨q,hq,hq',hi₁,hi₂,hi₃,hi₄,hy⟩ :=
    protected_axis (e:=5) N Dp hp hf ha h hb hB hn hr hk hx hF hi hs ht
  refine ⟨q,hq,hq',hi₁,hi₂,hi₃,hi₄,?_⟩
  obtain ⟨z,hz,hw⟩ := axis_weight (e:=4) A N hF hp hB
  have hs' : Set.InjOn (fun i => Aster71.Plane.Cramer.incl k (site i)) ↑I :=
    fun _ hx _ hy h => hi hx hy ((Aster71.Plane.Cramer.incl k).injective h)
  have hb' := crest_total (μ:=μ) (value:=fun i => Aster71.Plane.Cramer.incl k (value i)) hF hp hf he hw hd hs'
    (fun i h => by
      obtain ⟨_,hb,hh⟩ := center_contact_pow (ht i h)
      rw [hB] at hb hh
      exact ⟨hμ i h,hb,vertical_contact hh⟩)
  have hv := scalar_places hF hi (fun i _ => hV (site i))
  rw [natDegree_mul (left_ne_zero_of_mul hF) (right_ne_zero_of_mul hF),natDegree_map] at hz
  omega

end
end Aster71.Plane.Cramer.Tensor
end
noncomputable section
namespace Aster71.Plane.Cramer.Lens.Sieve.River
section
open MvPolynomial Finset Module
open scoped Classical
variable {k ι κ : Type} [Field k] {D B L e δ j n s R N a m : ℕ}
local notation "pc" => Polynomial.C
local notation "px" => Polynomial.X
variable {Γ Δ : Finset ι} {g : ι → Polynomial k} {S T : ι→k}
  {I : Finset κ} {site value : κ→k} {F : Poly k} {μ : κ → ℕ}
open QuadTaylor.Euler.Simple (applyTo narrow Four)
open Cubic.Grid.Arc (track)
variable {P Q : Four k}
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
def Vertical (I E : Finset κ) (μ : κ → ℕ) (H : ℕ) : Prop :=
  Window I μ (fun i => if i ∈ E then 627 else 307) H 6 641 247 9106
    (307*178305+312*E.card)

private theorem fuel (u : ℕ) (hu : u≤6) :
    54 * fee 6 174 64 12271 88 u + fee 6 641 247 9106 307 u ≤
    1923609040425 * Tensor.bank u + 103737927018296 := by
  interval_cases u <;> decide +kernel

private theorem chill (u : ℕ) (hu : u≤6) :
    fee 6 149 70 12256 67 u ≤ 58693879842 * Tensor.ridge 8 u + 1093137978407 := by
  interval_cases u <;> decide +kernel

theorem rich_cold {H : ℕ} (hi : I.card ≤ 262144)
    (hμ : ∀i∈I, μ i≤6) (hh : 6*132162≤H)
    (h : Rich I μ H 6 149 70 12256 67 (31*(70-31-1)*(m*(12256-31+1)^2))
      (adjust 4 70 31 12256*(132162*149+H+I.card*67+1-67*178305)))
    (hr : (∑i∈I,Tensor.ridge 8 (μ i)) + 8*(5*132162) + 4*(6*132162) ≤
      12*132162+12*H+3*m) : False := by
  have hv := sum_le_sum (s:=I) (fun i hi => chill (μ i) (hμ i hi))
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hv
  unfold Rich size weight adjust at h
  norm_num [size] at h
  omega

theorem rich_warm {H : ℕ} (hi : I.card ≤ 262144)
    (hμ : ∀i∈I, μ i≤6) (hh : 6*132162≤H)
    (h : Rich I μ H 6 174 64 12271 88 (25*(64-25-1)*(m*(12271-25+1)^2))
      (adjust 4 64 25 12271*(132162*174+H+I.card*88+1-88*178305)))
    (E : Finset κ) (he : E⊆I) (he₅ : ∀ i∈E, μ i=5) (hw : Vertical I E μ H)
    (hr : (∑i∈I,Tensor.bank (μ i)) + 19*(5*132162) + 3*(6*132162) ≤
      36*132162+22*H+4*m+3*E.card) : False := by
  have hv := sum_le_sum (s:=I) (fun i hi => fuel (μ i) (hμ i hi))
  rw [sum_add_distrib,←mul_sum,sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hv
  have hfee :
      (∑i∈I, fee 6 641 247 9106 (if i∈E then 627 else 307) (μ i)) =
      (∑i∈I, fee 6 641 247 9106 307 (μ i)) + E.card*36907025474320 := by
    have he' : E=I.filter (fun i => i∈E) := by ext i;simp only [mem_filter];exact ⟨fun h=>⟨he h,h⟩,And.right⟩
    conv_rhs => rhs;lhs;rw [he']
    rw [←smul_eq_mul,←sum_const,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    split
    · next h => rw [he₅ _ h];decide +kernel
    · simp
  unfold Vertical Window at hw
  rw [hfee] at hw
  unfold Rich size weight adjust at h
  norm_num [size] at h
  norm_num [weight,size] at hw
  omega


end
section
variable {β H : Four k} [CharP k 2130706433]
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
theorem Supply.cold
    (hs : Supply P Q (mesh I site 149 * mesh I site 67) 4 12225 132162 m)
    (hc : Chart Γ g S T P Q 4) (hp : Pure Q β H 132162 4)
    (hcop : IsRelPrime P Q) (hQ : Q≠0)
    (h : Data Γ g S T I site value (law P Q) 6 1 132162 μ)
    (ht : Cuts Γ g S T (law P Q) (149+31*4) 70 (12256+31))
    (ht' : Cuts Γ g S T (law P Q) (149+149) 70 12256)
    (hit : ∀z∈Γ,178305 ≤ (I.filter (fun i => (g z).eval (site i)=value i)).card)
    (hμ : ∀i∈I,μ i≤6) (ha : 178305≤I.card) (hi : I.card≤262144)
    (hh : 6*132162≤altitude 132162 (law P Q))
    (hr : (∑i∈I,Tensor.ridge 8 (μ i)) + 8*(5*132162) + 4*(6*132162) ≤
      12*132162+12*altitude 132162 (law P Q)+3*m) : False := by
  have hx := hs.pureCurrent (D:=149) (B:=70) (L:=12256) (J:=31)
    (R:=132162*149+altitude 132162 (law P Q)+I.card*67)
    hc hp hcop hQ h Dp Dp (by omega) Dp Dp ht
  have hu := rich (D:=149) (B:=70) (L:=12256) (δ:=4+2) (n:=67)
    (gain:=31*(70-31-1)*(m*(12256-31+1)^2)) (extra:=adjust 4 70 31 12256)
    h ⟨by decide,by decide,by decide,by decide,by decide⟩ Dp
    Dp ht' hit (fun i hi => (hμ i hi).trans Dp) ha hx
  exact rich_cold hi hμ hh hu hr


theorem Supply.warm
    (hs : Supply P Q (mesh I site 174 * mesh I site 88) 4 12246 132162 m)
    (hc : Chart Γ g S T P Q 4) (hp : Pure Q β H 132162 4)
    (hcop : IsRelPrime P Q) (hQ : Q≠0)
    (h : Data Γ g S T I site value (law P Q) 6 1 132162 μ)
    (ht : Cuts Γ g S T (law P Q) (174+25*4) 64 (12271+25))
    (ht' : Cuts Γ g S T (law P Q) (174+174) 64 12271)
    (hit : ∀z∈Γ,178305 ≤ (I.filter (fun i => (g z).eval (site i)=value i)).card)
    (hμ : ∀i∈I,μ i≤6) (ha : 178305≤I.card) (hi : I.card≤262144)
    (hh : 6*132162≤altitude 132162 (law P Q))
    (E : Finset κ) (he : E⊆I) (he₅ : ∀ i∈E, μ i=5)
    (hw : Vertical I E μ (altitude 132162 (law P Q)))
    (hr : (∑i∈I,Tensor.bank (μ i)) + 19*(5*132162) + 3*(6*132162) ≤
      36*132162+22*altitude 132162 (law P Q)+4*m+3*E.card) : False := by
  have hx := hs.pureCurrent (D:=174) (B:=64) (L:=12271) (J:=25)
    (R:=132162*174+altitude 132162 (law P Q)+I.card*88)
    hc hp hcop hQ h Dp Dp (by omega) Dp Dp ht
  have hu := rich (D:=174) (B:=64) (L:=12271) (δ:=4+2) (n:=88)
    (gain:=25*(64-25-1)*(m*(12271-25+1)^2)) (extra:=adjust 4 64 25 12271)
    h ⟨by decide,by decide,by decide,by decide,by decide⟩ Dp
    Dp ht' hit (fun i hi => (hμ i hi).trans Dp) ha hx
  exact rich_warm hi hμ hh hu E he he₅ hw hr


end
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
private theorem fee_crest (u : ℕ) (hu : u≤7) :
    fee 7 206 92 10474 86 u ≤ 12672591750 * Tensor.crest u + 1671017096653 := by
  interval_cases u <;> decide +kernel

theorem rich_seven {H : ℕ} (hi : I.card ≤ 262144)
    (hμ : ∀i∈I, μ i≤7) (hh : 7*132162≤H)
    (h : Rich I μ H 7 206 92 10474 86 (10*(92-10-1)*(m*(10474-10+1)^2))
      (adjust 5 92 10 10474*(132162*206+H+I.card*86+1-86*178305)))
    (hr : (∑i∈I,Tensor.crest (μ i)) + 35*(6*132162) ≤
      80*132162+35*H+7*m) : False := by
  have hv := sum_le_sum (s:=I) (fun i hi => fee_crest (μ i) (hμ i hi))
  rw [sum_add_distrib,←mul_sum,sum_const,smul_eq_mul] at hv
  unfold Rich size weight adjust at h
  norm_num [size] at h
  omega


end
section
variable {β H : Four k} [CharP k 2130706433]
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
theorem Supply.seven
    (hs : Supply P Q (mesh I site 206 * mesh I site 86) 5 10464 132162 m)
    (hc : Chart Γ g S T P Q 5) (hp : Pure Q β H 132162 5)
    (hcop : IsRelPrime P Q) (hQ : Q≠0)
    (h : Data Γ g S T I site value (law P Q) 7 1 132162 μ)
    (ht : Cuts Γ g S T (law P Q) (206+10*5) 92 (10474+10))
    (ht' : Cuts Γ g S T (law P Q) (206+206) 92 10474)
    (hit : ∀z∈Γ,178305 ≤ (I.filter (fun i => (g z).eval (site i)=value i)).card)
    (hμ : ∀i∈I,μ i≤7) (ha : 178305≤I.card) (hi : I.card≤262144)
    (hh : 7*132162≤altitude 132162 (law P Q))
    (hr : (∑i∈I,Tensor.crest (μ i)) + 35*(6*132162) ≤
      80*132162+35*altitude 132162 (law P Q)+7*m) : False := by
  have hx := hs.pureCurrent (D:=206) (B:=92) (L:=10474) (J:=10)
    (R:=132162*206+altitude 132162 (law P Q)+I.card*86)
    hc hp hcop hQ h Dp Dp (by omega) Dp Dp ht
  have hu := rich (D:=206) (B:=92) (L:=10474) (δ:=5+2) (n:=86)
    (gain:=10*(92-10-1)*(m*(10474-10+1)^2)) (extra:=adjust 5 92 10 10474)
    h ⟨by decide,by decide,by decide,by decide,by decide⟩ Dp
    Dp ht' hit (fun i hi => (hμ i hi).trans Dp) ha hx
  exact rich_seven hi hμ hh hu hr


end
section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
theorem vertical_of {H : ℕ} (E : Finset κ) (hs : E⊆I)
    (hg : 45000000000000000 ≤ Γ.card)
    (hit : ∀z∈Γ,178305 ≤ (I.filter (fun i => (g z).eval (site i)=value i)).card)
    (hm : ∀i∈E, (Γ.filter fun z=>(g z).eval (site i) ≠ value i).card ≤ 2*(2*194310)^2*496)
    (hw : ∀ Δ⊆Γ,2*(2*194310)^2*115000<Δ.card →
      (∀z∈Δ,307*178305+312*E.card ≤ ∑ i∈I.filter (fun i => (g z).eval (site i)=value i),
        (if i∈E then (627:ℕ) else 307)) → Vertical I E μ H) :
    Vertical I E μ H := by
  let J (z : ι) := I.filter fun i => (g z).eval (site i)=value i
  obtain ⟨Δ,hΔ,hc,hd⟩ := Pentagon.trim_mark (f:=40) (M:=2*(2*194310)^2*496) I Γ J
    (fun i => i∈E) (fun i hi h => by
      refine le_trans (card_le_card ?_) (hm i h)
      intro z hz
      obtain ⟨hz',hh⟩:=mem_filter.mp hz
      exact mem_filter.mpr ⟨hz',fun he => hh (mem_filter.mpr ⟨hi,he⟩)⟩)
  refine hw Δ hΔ (by omega) ?_
  intro z hz
  have he : (I.filter fun i=>i∈E)=E := by
    ext i
    rw [mem_filter]
    exact ⟨And.right,fun h => ⟨hs h,h⟩⟩
  have hb := hd z hz
  rw [he] at hb
  have ha : 178305 ≤ (J z).card := hit z (hΔ hz)
  have hq (i:κ) : (if i∈E then (627:ℕ) else 307) =
      307 + (if i∈E then 320 else 0) := by split <;> decide
  change _ ≤ ∑i∈J z, _
  simp only [hq,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul]
  omega


end
end
section
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module
open scoped Classical
open QuadTaylor.Euler.Simple (Four)
open QuadTaylor.Singular.Fine.Arrow (Firm)
variable {k : Type} [Field k] {κ : Type} {Γ : Finset k} {g : k → Polynomial k} {S T : k → k}
    {I : Finset κ} {site value : κ → k} {P Q β H : Four k} {μ : κ → ℕ}
    {a L N m : ℕ} {X₀ : Polynomial k}
section
set_option maxHeartbeats 2500000
set_option maxRecDepth 26000
theorem copy_supply (hs : Cramer.Sieve.River.Supply P Q X₀ a L N m) :
    Supply P Q X₀ a L N m := by
  obtain ⟨U,hi,φ,hp,hq,hb,hx,V,hv,hm,hf,hl,b,ha⟩ := hs
  exact ⟨U,hi,φ,hp,hq,hb,hx,V,hv,hm,hf,hl,b,⟨ha.inj,ha.xs,ha.ys,ha.ls,ha.rs⟩⟩

variable [CharP k 2130706433] [Infinite k]

theorem cuts_of_firm (h : Firm Γ g S T I site value P Q)
    {δ : ℕ} (hd : δ=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (D b L : ℕ) (hlim : D+b*δ+2*δ*(L+b)≤148980) : Cuts Γ g S T (law P Q) D b L := by
  intro G hG
  apply h.mixed_cuts hd D b L hlim G
  intro u hu
  have := hG u hu
  omega

open Polynomial (resultant)
open Tensor (fixedPlane angular)
theorem end_seven (h : Firm Γ g S T I site value P Q)
    (hd : 7=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    (hPure : Pure Q β H 132162 5)
    {P₀ : Polynomial (Polynomial k)} {U : Polynomial (Frozen k)}
    (hp : (fixedPlane k P₀).natDegree=5)
    (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k Q=Polynomial.C U*fixedPlane k P₀)
    (hn : IsRelPrime (fixedPlane k P₀) (angular k P Q 5))
    (hdisc : polarDisc 5 (fixedPlane k P₀)≠0)
    (hr : resultant (fixedPlane k P₀) (polar k P) 5 7 ≠ 0)
    (hk : resultant (fixedPlane k P₀) (fixedPlane k P₀).derivative 5 4 ≠ 0)
    (hU : U≠0) : False := by
  have he : degreeOf 1 Q+2≤7 := by
    rw [←polar_natDegree,hB,Polynomial.natDegree_C_mul hU,hp]
  have ht : Chart Γ g S T P Q 5 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  have hμ := (radial_budget (μ:=μ) h.reduced h.live hd (polar_natDegree Q) he h.sites
    (fun i _=>(hm i).1) 132162).1
  have hh : 7*132162≤altitude 132162 (law P Q) := hd ▸ law_altitude P h.live 132162
  have ha : (polar k P).natDegree≤7 := by rw [polar_natDegree];omega
  have hz : ((5:ℕ):Frozen k)≠0 := by
    rw [←map_natCast (Aster71.Plane.Cramer.incl k)]
    exact (map_ne_zero (Aster71.Plane.Cramer.incl k)).mpr ((CharP.cast_eq_zero_iff k 2130706433 5).not.mpr Dp)
  let X₀ := mesh I site 206 * mesh I site 86
  have hx : X₀≠0 := mul_ne_zero (mesh_ne _ _ _) (mesh_ne _ _ _)
  obtain ⟨q,hq,hq',h₁,h₂,h₃,h₄,hw⟩ := Tensor.protected_crest 132162 hz hp hf ha
    h.num.2.1 h.den.2.1 hB hn hdisc hr hk hx hU h.sites (h.size.trans Dp)
    hμ (fun i _ => (hm i).1)
  have hs := copy_supply (Cramer.Sieve.Gulf.grant hq Dp hp hB ha hq'
    h₁ h₂ h₃ h₄ 10464 132162)
  obtain ⟨q₀,_⟩ := h.sieve_data hd hm
  have hw₀ : Data Γ g S T I site value (law P Q) 7 1 132162 μ :=
    ⟨q₀.ne,Lens.law_slope h.num.2 h.den.2 h.live hd he,q₀.velocity,q₀.fst,q₀.snd,
     q₀.lower,q₀.upper,q₀.inj,h.degrees,q₀.zero⟩
  have ht₀ : 178305≤I.card := by
    have := h.large
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)
  exact hs.seven ht hPure h.reduced h.live hw₀
    (cuts_of_firm h hd _ _ _ Dp) (cuts_of_firm h hd _ _ _ Dp)
    h.hits hμ ht₀ h.size hh hw

end
section
variable [CharP k 2130706433] [Infinite k]
open Polynomial (resultant)
open Tensor (fixedPlane angular)
set_option maxHeartbeats 2500000
set_option maxRecDepth 26000
theorem end_six (h : Firm Γ g S T I site value P Q)
    (hd : 6=max (degreeOf 1 P) (degreeOf 1 Q+1))
    (hm : ∀ i, C (Polynomial.X-Polynomial.C (site i))^(μ i) ∣ tube (site i) (value i) (law P Q) ∧
      ¬C (Polynomial.X-Polynomial.C (site i))^(μ i+1) ∣ tube (site i) (value i) (law P Q))
    (hPure : Pure Q β H 132162 4)
    {P₀ : Polynomial (Polynomial k)} {U : Polynomial (Frozen k)}
    (hp : (fixedPlane k P₀).natDegree=4)
    (hf : (fixedPlane k P₀).IsPrimitive)
    (hB : polar k Q=Polynomial.C U*fixedPlane k P₀)
    (hn : IsRelPrime (fixedPlane k P₀) (angular k P Q 4))
    (hdisc : polarDisc 4 (fixedPlane k P₀)≠0)
    (hr : resultant (fixedPlane k P₀) (polar k P) 4 6 ≠ 0)
    (hk : resultant (fixedPlane k P₀) (fixedPlane k P₀).derivative 4 3 ≠ 0)
    (hU : U≠0) : False := by
  have he : degreeOf 1 Q+2≤6 := by
    rw [←polar_natDegree,hB,Polynomial.natDegree_C_mul hU,hp]
  have ht : Chart Γ g S T P Q 4 :=
    ⟨⟨h.num.2,h.den.2,by omega,by omega⟩,h.equation,h.reg⟩
  have hμ := (radial_budget (μ:=μ) h.reduced h.live hd (polar_natDegree Q) he h.sites
    (fun i _=>(hm i).1) 132162).1
  have hh : 6*132162≤altitude 132162 (law P Q) := hd ▸ law_altitude P h.live 132162
  have ha : (polar k P).natDegree=6 := by rw [polar_natDegree];omega
  have hz : ((4:ℕ):Frozen k)≠0 := by
    rw [←map_natCast (Aster71.Plane.Cramer.incl k)]
    exact (map_ne_zero (Aster71.Plane.Cramer.incl k)).mpr ((CharP.cast_eq_zero_iff k 2130706433 4).not.mpr Dp)
  let X₀ := (mesh I site 149 * mesh I site 67) * (mesh I site 174 * mesh I site 88)
  have hx : X₀≠0 := mul_ne_zero
    (mul_ne_zero (mesh_ne _ _ _) (mesh_ne _ _ _)) (mul_ne_zero (mesh_ne _ _ _) (mesh_ne _ _ _))
  obtain ⟨q,hq,hq',h₁,h₂,h₃,h₄,hw⟩ := Tensor.protected_bank 132162 hz hp hf ha
    h.num.2 h.den.2.1 hB hn hdisc hr hk hx hU h.sites (h.size.trans Dp)
    hμ (fun i _ => (hm i).1)
  unfold X₀ at h₄
  rw [Polynomial.map_mul] at h₄
  obtain ⟨q₀,_⟩ := h.sieve_data hd hm
  have hw₀ : Data Γ g S T I site value (law P Q) 6 1 132162 μ :=
    ⟨q₀.ne,Lens.law_slope h.num.2 h.den.2 h.live hd he,q₀.velocity,q₀.fst,q₀.snd,
     q₀.lower,q₀.upper,q₀.inj,h.degrees,q₀.zero⟩
  have ht₀ : 178305≤I.card := by
    have := h.large
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0<Γ.card)
    exact (h.hits z hz).trans (Finset.card_filter_le ..)

  rcases hw with hc|hw
  · have hs := copy_supply (Cramer.Sieve.Gulf.grant hq Dp hp hB ha.le hq'
      h₁ h₂ h₃ h₄.of_mul_left_left 12225 132162)
    exact hs.cold ht hPure h.reduced h.live hw₀
      (cuts_of_firm h hd _ _ _ Dp) (cuts_of_firm h hd _ _ _ Dp)
      h.hits hμ ht₀ h.size hh hc
  have hs := copy_supply (Cramer.Sieve.Gulf.grant hq Dp hp hB ha.le hq'
    h₁ h₂ h₃ h₄.of_mul_left_right 12246 132162)
  let E := Tensor.green I μ P Q site value
  have hu : E ⊆ I := filter_subset ..
  have he₅ : ∀ i∈E,μ i=5 := fun _ hi => (mem_filter.mp hi).2.1
  refine hs.warm ht hPure h.reduced h.live hw₀
    (cuts_of_firm h hd _ _ _ Dp) (cuts_of_firm h hd _ _ _ Dp)
    h.hits hμ ht₀ h.size hh E hu he₅ ?_ hw
  refine vertical_of E hu h.large h.hits ?_ ?_
  · intro i hi
    obtain ⟨ha₀,hR⟩ := (mem_filter.mp hi).2.2
    have hx := (hm i).1
    rw [he₅ i hi] at hx
    exact h.miss_six_quad (by omega) (by omega) hx ha₀ hR
  intro Δ hΔ hc hv
  refine h.lens_window hd he hm Δ hΔ 641 247 9106 (307*178305+312*E.card)
    (fun i=>if i∈E then 627 else 307) Dp Dp Dp
    Dp Dp hc ?_ hv
  intro i hi
  have hi' := hμ i hi
  split <;> omega

end
end
end Aster71.Plane.Cramer.Lens.Sieve.River
end
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
set_option backward.isDefEq.respectTransparency false
open Polynomial Finset Cramer Euler.Simple
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B P Q β R : Form k}
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ d e H N : ℕ} {μ : α → ℕ}
local notation "mc" => MvPolynomial.C
open Slab
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
private theorem roof_check (d : ℕ) (hd₁ : 5≤d) (hd₂ : d≤7) :
    let w : Test := ⟨134,103,6800,58,0,0,0,0,0,0,0⟩
    w.windows d ∧
    ∀ i : Fin (d+2), 262144*w.right d i.val+w.full ≤
      262144*w.left d i.val+w.fixed d+(d+1)*132162*w.count d := by
  unfold Test.windows
  interval_cases d <;> decide +kernel

private theorem roof_cap (h : Upper I μ H d) (hd₁ : 5≤d) (hd₂ : d≤7)
    (hi : I.card≤262144) (hu : ∀ i∈I,μ i≤d+1) :
    H≤(d+1)*132162 := by
  let w : Test := ⟨134,103,6800,58,0,0,0,0,0,0,0⟩
  obtain ⟨hw,hf⟩:=roof_check _ hd₁ hd₂
  have hc : w.count d>0 := by unfold w;interval_cases d <;> decide +kernel
  have hx : w.full ≤ w.fixed d+(d+1)*132162*w.count d := by
    unfold w;interval_cases d <;> decide +kernel
  have hp := w.upper h hw
  have ha : (∑ i∈I, (262144*w.right d (μ i)+w.full)) ≤
      ∑ i∈I, (262144*w.left d (μ i)+w.fixed d+(d+1)*132162*w.count d) := by
    apply sum_le_sum
    intro i hi
    exact hf ⟨μ i,Nat.lt_succ_of_le (hu i hi)⟩
  simp only [sum_add_distrib,sum_const,smul_eq_mul,←mul_sum] at ha
  have he := Nat.mul_le_mul_left 262144 hp
  have hq := Nat.mul_le_mul_left (262144-I.card) hx
  rw [Nat.mul_add, Nat.sub_mul,Nat.sub_mul,Nat.sub_mul] at hq
  have hr := Nat.mul_le_mul_right w.full hi
  have hs := Nat.mul_le_mul_right (w.fixed d) hi
  have ht := Nat.mul_le_mul_right ((d+1)*132162*w.count d) hi
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at he
  exact Nat.le_of_mul_le_mul_right (by omega : H*w.count d ≤ (d+1)*132162*w.count d) hc

theorem Firm.roof [Infinite k] [CharP k 2130706433] (h : Firm Γ g S T I site value A B)
    (hd : d=max (degreeOf 1 A) (degreeOf 1 B+1)) (hd₁ : 5≤d) (hd₂ : d≤7) :
    altitude 132162 (law A B) ≤ (d+1)*132162 := by
  obtain ⟨μ,hm⟩:=tube_powers site value (law_ne (A:=A) h.live)
  exact roof_cap (h.slab_upper hd hm) hd₁ hd₂ h.size
    (contact_budget (value:=value) (μ:=μ) h.reduced h.live hd h.sites (fun i _ => (hm i).1)).2

end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
open Polynomial Finset Cramer Euler.Simple
open MvPolynomial (degreeOf)
open scoped Classical
variable {k K : Type} [Field k] [Field K]
variable {A B P Q β R : Form k}
variable {α : Type} {Γ : Finset k} {g : k → k[X]} {S T : k → k}
    {I : Finset α} {site value : α → k} {δ d e H N : ℕ} {μ : α → ℕ}
local notation "mc" => MvPolynomial.C
section
open Cubic.Fuss
private theorem attach_low (F : Salt k) : degreeOf 0 (attach k F)≤0 := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [Cubic.Fuss.attach]
  | add F G hf hg =>
    rw [map_add]
    exact (MvPolynomial.degreeOf_add_le ..).trans (max_le hf hg)
  | mul_X F i hf =>
    rw [map_mul]
    refine (MvPolynomial.degreeOf_mul_le ..).trans ((Nat.add_le_add hf le_rfl).trans ?_)
    fin_cases i <;> simp [Cubic.Fuss.attach,MvPolynomial.degreeOf_X]

theorem polar_free_low {U : (Frozen k)[X]} (hu : polar k β=C U) :
    degreeOf 0 β≤U.natDegree := by
  conv_lhs => rw [reassemble β]
  refine (MvPolynomial.degreeOf_sum_le ..).trans (Finset.sup_le fun p hp => ?_)
  by_cases h : U.natDegree<p.1
  · have he : Euler.Simple.pick β p.1 p.2=0 := by
      apply IsFractionRing.injective (Salt k) (Frozen k)
      rw [← Origin.polar_pick,hu,coeff_C]
      split
      · rw [coeff_eq_zero_of_natDegree_lt h,map_zero]
      rw [coeff_zero,map_zero]
    simp [he]
  refine (MvPolynomial.degreeOf_mul_le ..).trans ((Nat.add_le_add
    ((MvPolynomial.degreeOf_mul_le ..).trans ((Nat.add_le_add (attach_low _) (MvPolynomial.degreeOf_pow_le ..))))
    (MvPolynomial.degreeOf_pow_le ..)).trans ?_)
  simpa [MvPolynomial.degreeOf_X] using le_of_not_gt h

theorem scalar_span {U : (Frozen k)[X]} {P₀ : (Frozen k)[X][X]}
    (hu : polar k B = C U * P₀) (hn : U≠0) (hp : P₀≠0) (he : P₀.natDegree=e) (A : Form k) :
    U.natDegree + (e+1)*N ≤ altitude N (law A B) := by
  have hl : P₀.coeff e≠0 := by rw [←he,coeff_natDegree];exact leadingCoeff_ne_zero.mpr hp
  have hv := (polar_weights A B N).2 e (by rw [hu,coeff_C_mul]; exact mul_ne_zero hn hl)
  rw [hu,coeff_C_mul,natDegree_mul hn hl] at hv
  have hB : B≠0 := by
    intro h
    rw [h,map_zero] at hu
    exact mul_ne_zero (C_ne_zero.mpr hn) hp hu.symm
  have hh := law_altitude A hB N
  have hx : N ≤ altitude N (law A B) := by
    have ht:= (Nat.mul_le_mul_right N (show 1 ≤ max (degreeOf 1 A) (degreeOf 1 B+1) by omega)).trans hh
    rwa [one_mul] at ht
  rw [Nat.succ_mul]
  omega

theorem Firm.pure_of_split [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B)
    (hd : e+1=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl : 4≤e) (hh : e≤6)
    (hs : B=β*R) (hβ : degreeOf 1 β=0)
    (hR : degreeOf 2 R=0) (hR' : degreeOf 3 R=0) (he : degreeOf 1 B=e) :
    Sieve.River.Pure B β R 132162 e := by
  have h₀ : β*R≠0 := hs ▸ h.live
  have hn:=left_ne_zero_of_mul h₀
  have hp:=right_ne_zero_of_mul h₀
  rw [hs,MvPolynomial.degreeOf_mul_eq hn hp,hβ,zero_add] at he
  have hu := (eq_C_of_natDegree_eq_zero ((polar_natDegree β).trans hβ))
  have hU := (map_ne_zero_iff (polar k) (polar_injective k)).mpr hn
  rw [hu] at hU
  have hf : polar k B=C ((polar k β).coeff 0) * polar k R := by rw [hs,map_mul,←hu]
  have hw := scalar_span (N:=132162) hf (C_ne_zero.mp hU)
    ((map_ne_zero_iff (polar k) (polar_injective k)).mpr hp) ((polar_natDegree R).trans he) A
  have hc := h.roof hd (by omega) (by omega)
  have hb := h.den.2
  rw [hs] at hb
  obtain ⟨hx,hy⟩:=hb
  rw [MvPolynomial.degreeOf_mul_eq hn hp] at hx hy
  refine ⟨hs,hβ,⟨by omega,by omega⟩,(polar_free_low hu).trans ?_,hR,hR',he⟩
  rw [Nat.succ_mul] at hc
  omega

end
section
open Tensor (fixedPlane)
open MvPolynomial (degreeOf_mul_eq)
def riverPanel (R₀ : k[X][X]) : Form k :=
  eval₂RingHom (Aster71.Plane.Cramer.base k) (MvPolynomial.X 1) R₀

theorem panel_polar (R₀ : k[X][X]) :
    polar k (riverPanel R₀)=fixedPlane k R₀ := by
  have he : (polar k).comp (eval₂RingHom (Aster71.Plane.Cramer.base k) (MvPolynomial.X 1)) =
      mapRingHom (mapRingHom (Aster71.Plane.Cramer.incl k)) := by
    apply Polynomial.ringHom_ext
    · intro a
      simpa using Sieve.Gulf.polar_base a
    simp [polar]
  exact DFunLike.congr_fun he R₀

private theorem panel_degree (R₀ : k[X][X]) (v : Fin 4) (hv : v≠0) (hv' : v≠1) :
    degreeOf v (riverPanel R₀)=0 := by
  unfold riverPanel
  induction R₀ using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add]
    exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le ..).trans (max_le ha.le hb.le))
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
    rw [show eval₂RingHom (Aster71.Plane.Cramer.base k) (MvPolynomial.X 1) (C a)=Aster71.Plane.Cramer.base k a by simp,
      show eval₂RingHom (Aster71.Plane.Cramer.base k) (MvPolynomial.X 1) «X»=MvPolynomial.X 1 by simp]
    exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le ..).trans
      ((Nat.add_le_add (base_degree _ _ hv).le (MvPolynomial.degreeOf_pow_le ..)).trans
        (by simp [MvPolynomial.degreeOf_X,hv',Ne.symm hv'])))

theorem split_panel {U : (Frozen k)[X]} {R₀ : k[X][X]}
    (hn : B ≠ 0) (hu : polar k B=C U * fixedPlane k R₀) :
    ∃ β R : Form k,B=β*R ∧ degreeOf 1 β=0 ∧ degreeOf 2 R=0 ∧ degreeOf 3 R=0 ∧ polar k R ∣ fixedPlane k R₀ := by
  obtain ⟨G,β,R,hcop,hG,hβ⟩ := UniqueFactorizationMonoid.exists_reduced_factors' (riverPanel R₀) B hn
  have h₀ : R*β ≠ 0 := by rwa [hβ]
  have hr:=left_ne_zero_of_mul h₀
  have hb:=right_ne_zero_of_mul h₀
  have hr' := (map_ne_zero_iff (polar k) (polar_injective k)).mpr hr
  have hg : riverPanel R₀≠0 := by
    intro h
    rw [←panel_polar,h,map_zero,mul_zero] at hu
    exact hn (polar_injective k (hu.trans (map_zero _).symm))
  have hg' : G≠0 := right_ne_zero_of_mul (show R*G≠0 by rwa [hG])
  have he : polar k β=C U * polar k G := by
    apply mul_left_cancel₀ hr'
    rw [←map_mul,hβ,hu,← panel_polar,←hG,map_mul]
    ring
  have hv : IsUnit (polar k G) := polar_prime hcop dvd_rfl (by exact ⟨C U, by rw [he];ring⟩)
  have hx := natDegree_eq_zero_of_isUnit hv
  have h₁ : degreeOf 1 β=0 := by
    rw [←polar_natDegree,he]
    have h := natDegree_C_mul_le U (polar k G)
    omega
  have hy (i : Fin 4) (h : i≠0) (h' : i≠1) : degreeOf i R=0 := by
    have := panel_degree R₀ i h h'
    rw [←hG,degreeOf_mul_eq hr hg'] at this
    omega
  exact ⟨β,R,by rw [←hβ,mul_comm],h₁,hy _ Dp Dp,hy _ Dp Dp,by
    rw [← panel_polar,←hG,map_mul]
    exact dvd_mul_right _ _⟩

end
section
theorem Firm.lens_of_split [Infinite k] [CharP k 2130706433]
    (h : Firm Γ g S T I site value A B)
    (hd : e+2=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl : 3≤e) (hh : e≤5)
    (hs : B=β*R) (hβ : degreeOf 1 β=0)
    (hR : degreeOf 2 R=0) (hR' : degreeOf 3 R=0) (he : degreeOf 1 B=e) :
    Lens.Sieve.River.Pure B β R 132162 e := by
  have h₀ : β*R≠0 := hs ▸ h.live
  have hn:=left_ne_zero_of_mul h₀
  have hp:=right_ne_zero_of_mul h₀
  rw [hs,MvPolynomial.degreeOf_mul_eq hn hp,hβ,zero_add] at he
  have hu := (eq_C_of_natDegree_eq_zero ((polar_natDegree β).trans hβ))
  have hU := (map_ne_zero_iff (polar k) (polar_injective k)).mpr hn
  rw [hu] at hU
  have hf : polar k B=C ((polar k β).coeff 0) * polar k R := by rw [hs,map_mul,←hu]
  have hw := scalar_span (N:=132162) hf (C_ne_zero.mp hU)
    ((map_ne_zero_iff (polar k) (polar_injective k)).mpr hp) ((polar_natDegree R).trans he) A
  have hc := h.roof hd (by omega) (by omega)
  have hb := h.den.2
  rw [hs] at hb
  obtain ⟨hx,hy⟩:=hb
  rw [MvPolynomial.degreeOf_mul_eq hn hp] at hx hy
  refine ⟨hs,hβ,⟨by omega,by omega⟩,(polar_free_low hu).trans ?_,hR,hR',he⟩
  rw [Nat.succ_mul, Nat.succ_mul] at hc
  rw [Nat.succ_mul] at hw
  omega


open Tensor (fixedPlane)

variable [Infinite k] [CharP k 2130706433] {P₀ : k[X][X]} {U : (Frozen k)[X]}

theorem Firm.channel (h : Firm Γ g S T I site value A B)
    (hd : e+1=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl : 4≤e) (hh : e≤6)
    (hp : (fixedPlane k P₀).natDegree=e) (hB : polar k B=C U * fixedPlane k P₀) (hU : U≠0) :
    ∃ β R : Form k,Sieve.River.Pure B β R 132162 e ∧ polar k R ∣ fixedPlane k P₀ := by
  obtain ⟨β,R,hb,h₁,h₂,h₃,hr⟩:=split_panel h.live hB
  exact ⟨β,R,h.pure_of_split hd hl hh hb h₁ h₂ h₃ (by
    rw [←polar_natDegree,hB,natDegree_C_mul hU,hp]),hr⟩

theorem Firm.channel_lens (h : Firm Γ g S T I site value A B)
    (hd : e+2=max (degreeOf 1 A) (degreeOf 1 B+1)) (hl : 3≤e) (hh : e≤5)
    (hp : (fixedPlane k P₀).natDegree=e) (hB : polar k B=C U * fixedPlane k P₀) (hU : U≠0) :
    ∃ β R : Form k,Lens.Sieve.River.Pure B β R 132162 e ∧ polar k R ∣ fixedPlane k P₀ := by
  obtain ⟨β,R,hb,h₁,h₂,h₃,hr⟩:=split_panel h.live hB
  exact ⟨β,R,h.lens_of_split hd hl hh hb h₁ h₂ h₃ (by
    rw [←polar_natDegree,hB,natDegree_C_mul hU,hp]),hr⟩

end
end Aster71.Plane.QuadTaylor.Singular.Fine.Arrow
end
