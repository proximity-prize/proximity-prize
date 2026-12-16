import ProximityPrize.SubmissionBinaryLower.QuotientSpace
import ProximityPrize.SubmissionBinaryLower.Moments
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407RectangularOrdinate

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402Cofactor
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

noncomputable def ydeg {A : Type*} [CommRing A] (P : ContactPoly A) : ℕ :=
  (Polynomial.Bivariate.swap P).natDegree

private theorem swap_coeff {R : Type*} [CommRing R] (P : Polynomial R[X]) (a b : ℕ) :
    ((Polynomial.Bivariate.swap P).coeff a).coeff b=(P.coeff b).coeff a := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,coeff_add,hp,hq]
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add u v hu hv => simp only [map_add,coeff_add,hu,hv]
    | monomial i c =>
      rw [Polynomial.Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial,Finsupp.single_apply]
      by_cases a=i <;> by_cases b=j <;> simp [*,eq_comm]

theorem ydeg_le_iff {A : Type*} [CommRing A] (P : ContactPoly A) (d : ℕ) :
    ydeg P≤d ↔ ∀ k,(P.coeff k).natDegree≤d := by
  constructor
  · intro h k
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [←swap_coeff P j k]
    rw [coeff_eq_zero_of_natDegree_lt (h.trans_lt hj),coeff_zero]
  · intro h
    unfold ydeg
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    apply Polynomial.ext
    intro k
    rw [swap_coeff,coeff_eq_zero_of_natDegree_lt ((h k).trans_lt hj),coeff_zero]

theorem ydeg_mul {A : Type*} [CommRing A] [IsDomain A] (P Q : ContactPoly A)
    (p : P≠0) (q : Q≠0) : ydeg (P*Q)=ydeg P+ydeg Q := by
  unfold ydeg
  have np : Polynomial.Bivariate.swap P≠0 :=
    fun h => p (Polynomial.Bivariate.swap.injective (h.trans (map_zero _).symm))
  have nq : Polynomial.Bivariate.swap Q≠0 :=
    fun h => q (Polynomial.Bivariate.swap.injective (h.trans (map_zero _).symm))
  rw [map_mul,natDegree_mul np nq]

def ordinate (e : ℕ×ℕ×ℕ×ℕ) : ℕ := 2*e.2.2.1+e.2.1

abbrev CappedSlots (w W s q T d : ℕ) :=
  {i : Slots w W s q T // ordinate i.1.val≤d}

variable {K : Type*} [Field K]

noncomputable def extend (w W s q T d : ℕ) :
    (CappedSlots w W s q T d→K)→ₗ[K](Slots w W s q T→K) where
  toFun u i := if h : ordinate i.1.val≤d then u ⟨i,h⟩ else 0
  map_add' u v := by
    funext i
    let pos := ordinate i.1.val≤d
    change (if h : pos then (u+v) ⟨i,h⟩ else 0) =
      (if h : pos then u ⟨i,h⟩ else 0)+(if h : pos then v ⟨i,h⟩ else 0)
    by_cases h : pos <;> simp [h]
  map_smul' a u := by
    funext i
    let pos := ordinate i.1.val≤d
    change (if h : pos then (a • u) ⟨i,h⟩ else 0) =
      a • (if h : pos then u ⟨i,h⟩ else 0)
    by_cases h : pos <;> simp [h]

noncomputable def restrict (w W s q T d : ℕ) :
    (Slots w W s q T→K)→ₗ[K](CappedSlots w W s q T d→K) where
  toFun u i := u i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_extend (w W s q T d : ℕ) (u : CappedSlots w W s q T d→K) :
    restrict w W s q T d (extend w W s q T d u)=u := by
  funext ⟨i,hi⟩
  change (if h : ordinate i.1.val≤d then u ⟨i,h⟩ else 0)=u ⟨i,hi⟩
  rw [dif_pos hi]

private theorem basis_cap {A : Type*} [CommRing A] (e : ℕ×ℕ×ℕ×ℕ) (hr : e.2.1<2) :
    ∀ k,((kerDBasisPoly (A:=A) e).coeff k).natDegree≤ordinate e := by
  rcases e with ⟨k,r,b,a⟩
  change r<2 at hr
  intro l
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  apply Polynomial.ext
  intro i
  rw [coeff_kerDBasisPoly k r b a hr,coeff_zero]
  change 2*b+r<j at hj
  have e0 : j≠2*b := by omega
  rcases (show r=0∨r=1 by omega) with rfl|rfl
  · simp [e0]
  · have e1 : j≠2*b+1 := by omega
    simp [e0,e1]

private theorem decode_zero {w W s q T d : ℕ} (u : CappedSlots w W s q T d→K)
    (e : KerDIdx w W s) (h : ¬ordinate e.val≤d) :
    decode (width q T) (extend w W s q T d u) e=0 := by
  unfold decode
  have ex : (fun t : Fin (width q T e) => extend w W s q T d u ⟨e,t⟩)=0 := by
    funext i
    change (if hi : ordinate e.val≤d then u ⟨⟨e,i⟩,hi⟩ else 0)=0
    rw [dif_neg h]
  rw [ex,map_zero]
  rfl

theorem capped_source {w W s q T d : ℕ} (hw : 0<w) (u : CappedSlots w W s q T d→K) :
    ydeg (source q T (extend w W s q T d u))≤d := by
  rw [ydeg_le_iff]
  intro k
  unfold source
  rw [Polynomial.finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro e _
  classical
  by_cases h : ordinate e.val≤d
  · simp only [cC,coeff_C_mul]
    have hr := ((mem_kerDIdxFinset_iff w W s hw _ _ _ _).mp e.property).1
    exact natDegree_mul_le.trans (by
      rw [natDegree_C,zero_add]
      exact (basis_cap e.val hr k).trans h)
  · rw [decode_zero u e h]
    simp [cC]

theorem span_capped [CharP K 2] {w W s q T d : ℕ} (hw : 0<w)
    (P : ContactPoly (Polynomial K)) (inv : contactDeriv P=0) (sp : P.natDegree≤s)
    (wg : wdeg w P≤W) (seed : mixed q P≤T) (yc : ydeg P≤d) :
    ∃ u : CappedSlots w W s q T d→K,source q T (extend w W s q T d u)=P := by
  obtain ⟨v,hv⟩ := source_spans hw P inv sp wg seed
  let u := restrict w W s q T d v
  have e : extend w W s q T d u=v := by
    funext i
    change (if hi : ordinate i.1.val≤d then v i else 0)=v i
    split_ifs with hi
    · rfl
    · have rd := read_source hw v
      rw [hv] at rd
      rw [←congrFun rd i]
      have c := (ydeg_le_iff P d).mp yc i.1.val.1
      unfold B6402QuotientSpace.read coord
      have he : (P.coeff i.1.val.1).coeff (ordinate i.1.val)=0 :=
        coeff_eq_zero_of_natDegree_lt (c.trans_lt (Nat.lt_of_not_ge hi))
      change (0:K)=((((P.coeff i.1.val.1).coeff (ordinate i.1.val)).coeff (2*i.1.val.2.2.2)).coeff i.2.val)
      rw [he,coeff_zero,coeff_zero]
  exact ⟨u,by rw [e]; exact hv⟩

noncomputable def cappedMultiples (F : ContactPoly (Polynomial K)) (w W s q T d : ℕ) :
    (CappedSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F) (d-ydeg F)→K)→ₗ[K]
      (CappedSlots w W s q T d→K) :=
  (restrict w W s q T d).comp ((multiples F w W s q T).comp
    (extend w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F) (d-ydeg F)))

theorem proper_capped [CharP K 2] (F : ContactPoly (Polynomial K)) (w W s q T d : ℕ)
    (hw : 0<w) (hirr : Irreducible F) (hR : 0<F.natDegree) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F))
    (u : CappedSlots w W s q T d→K)
    (outside : u∉LinearMap.range (cappedMultiples F w W s q T d)) :
    resultant F (source q T (extend w W s q T d u)) F.natDegree s≠0 := by
  let v := extend w W s q T d u
  let G := source q T v
  obtain ⟨gD,gs,gW,gT⟩ := source_bounds hw v
  have rd : B6402QuotientSpace.read w W s q T G=v := read_source hw v
  have Gne : G≠0 := by
    intro h
    have vz : v=0 := by rw [←rd,h]; funext i; simp [B6402QuotientSpace.read,coord]
    have uz : u=0 := by
      rw [←restrict_extend w W s q T d u]
      change restrict w W s q T d v=0
      rw [vz,map_zero]
    exact outside (uz ▸ Submodule.zero_mem _)
  apply resultant_ne_zero_of_not_dvd F G F.natDegree s hirrK rfl hR gs Gne
  rintro ⟨c,h⟩
  obtain ⟨P,e,pD,ps,pW,pT⟩ := bounded_cofactor hirr hR Gne inv gD q T w W s gs gW gT ⟨c,h⟩
  have nc : P≠0 := right_ne_zero_of_mul (e ▸ Gne)
  have yd : ydeg P≤d-ydeg F := by
    have hc : ydeg G≤d := capped_source hw u
    rw [e,ydeg_mul F P hirr.ne_zero nc] at hc
    omega
  obtain ⟨a,ea⟩ := span_capped hw P pD ps pW pT yd
  apply outside
  refine ⟨a,?_⟩
  change restrict w W s q T d
    (B6402QuotientSpace.read w W s q T (F*source q (T-mixed q F) (extend w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F) (d-ydeg F) a)))=u
  rw [ea,←e,rd]
  exact restrict_extend w W s q T d u

end ProximityPrize.SubmissionBinaryLower.B6407RectangularOrdinate
