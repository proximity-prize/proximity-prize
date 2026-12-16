import ProximityPrize.SubmissionBinaryLower.HomogeneousShearCoordinates6407
import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearLine6407
import ProximityPrize.SubmissionBinaryLower.GroupOfRegularSystem
set_option Elab.async false

-- merged module ContactTotalDegree6407
section Merged_ContactTotalDegree6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open Polynomial B6401ContactKerD B6401QuotInterp
open B6407HomogeneousShear B6407RectangularOrdinate
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000

variable {A : Type*} [CommRing A]

def TotalCap (P : ContactPoly A) (d : ℕ) : Prop :=
  ∀ k j,d< k+j → (P.coeff k).coeff j=0

theorem totalCap_le_mono {P : ContactPoly A} {d e : ℕ} (h : TotalCap P d) (de : d≤ e) :
    TotalCap P e := fun k j gt => h k j (de.trans_lt gt)

private theorem caps_exist (P : ContactPoly A) : ∃ d,TotalCap P d := by
  refine ⟨P.natDegree+ydeg P,?_⟩
  intro k j large
  by_contra ne
  have kdeg : k≤ P.natDegree := by
    apply le_natDegree_of_ne_zero
    intro z
    exact ne (by simp [z])
  have jdeg := (le_natDegree_of_ne_zero ne).trans ((ydeg_le_iff _ _).mp le_rfl k)
  omega

noncomputable def totalDegree (P : ContactPoly A) : ℕ := Nat.find (caps_exist P)

theorem totalDegree_le {P : ContactPoly A} {d : ℕ} :
    totalDegree P≤ d ↔ TotalCap P d := by
  constructor
  · intro h
    exact totalCap_le_mono (Nat.find_spec (caps_exist P)) h
  · exact Nat.find_min' (caps_exist P)

theorem highest_piece_ne (P : ContactPoly A) (ne : P≠0) : piece (totalDegree P) P≠0 := by
  intro z
  let d := totalDegree P
  have old : TotalCap P d := (totalDegree_le).mp le_rfl
  by_cases h : d=0
  · have e := piece_sum P d old
    rw [h,show (0:ℕ)+1=1 by decide,Finset.sum_range_one] at e
    have zz : piece d P=0 := z
    rw [←h,zz] at e
    exact ne e.symm
  · have new : TotalCap P (d-1) := by
      intro k j gt
      by_cases large : d< k+j
      · exact old _ _ large
      have eq : k+j=d := by omega
      have zz : piece d P=0 := z
      have ec := congrArg (fun Q : ContactPoly A => (Q.coeff k).coeff j) zz
      rw [piece_coeff,if_pos eq,coeff_zero,coeff_zero] at ec
      exact ec
    have min : d≤ d-1 := totalDegree_le.mpr new
    omega

theorem highest_piece_mul (P Q : ContactPoly A) (d e : ℕ)
    (pc : TotalCap P d) (qc : TotalCap Q e) :
    piece (d+e) (P*Q)=piece d P*piece e Q := by
  classical
  have Psum := piece_sum P d pc
  have Qsum := piece_sum Q e qc
  conv_lhs => rw [←Psum,←Qsum]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum,piece_map_sum]
  rw [Finset.sum_eq_single d]
  · rw [Finset.sum_eq_single e]
    · exact piece_of_homogeneous (homogeneous_mul (piece_homogeneous d P) (piece_homogeneous e Q))
    · intro j hj jne
      have neq : d+e≠d+j := by omega
      rw [piece_homogeneous_eq (homogeneous_mul (piece_homogeneous d P) (piece_homogeneous j Q)),if_neg neq]
    · simp
  · intro i hi ine
    apply Finset.sum_eq_zero
    intro j hj
    have il := Finset.mem_range.mp hi
    have jl := Finset.mem_range.mp hj
    have neq : d+e≠i+j := by omega
    rw [piece_homogeneous_eq (homogeneous_mul (piece_homogeneous i P) (piece_homogeneous j Q)),if_neg neq]
  · simp

theorem product_lower [IsDomain A] (P Q : ContactPoly A) (p : P≠0) (q : Q≠0) :
    totalDegree P+totalDegree Q≤ totalDegree (P*Q) := by
  by_contra! large
  have zero : piece (totalDegree P+totalDegree Q) (P*Q)=0 := by
    apply Polynomial.ext
    intro k
    apply Polynomial.ext
    intro j
    rw [piece_coeff]
    split_ifs with h
    · rw [(totalDegree_le.mp le_rfl) k j (large.trans_le (le_of_eq h.symm)),coeff_zero,coeff_zero]
    · rw [coeff_zero,coeff_zero]
  rw [highest_piece_mul P Q _ _ (totalDegree_le.mp le_rfl) (totalDegree_le.mp le_rfl)] at zero
  exact (mul_ne_zero (highest_piece_ne P p) (highest_piece_ne Q q)) zero

theorem totalCap_coeff {P : ContactPoly A} {d : ℕ} (h : TotalCap P d) (k : ℕ)
    (nz : P.coeff k≠0) : (P.coeff k).natDegree+k≤ d := by
  by_contra! gt
  have v : (P.coeff k).coeff (P.coeff k).natDegree≠0 :=
    leadingCoeff_ne_zero.mpr nz
  exact v (h _ _ (by omega))

theorem slope_one_quartic (P : ContactPoly A)
    (lin : P.natDegree=1) (f0 : (P.coeff 0).natDegree≤5) (f1 : (P.coeff 1).natDegree=4) :
    totalDegree P=5 := by
  apply Nat.le_antisymm
  · apply totalDegree_le.mpr
    intro k j h
    rcases k with _|(_|k)
    · exact coeff_eq_zero_of_natDegree_lt (f0.trans_lt (by omega))
    · exact coeff_eq_zero_of_natDegree_lt (f1.le.trans_lt (by omega))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree< k+2),coeff_zero]
  · by_contra! small
    have ne : (P.coeff 1).coeff 4≠0 := by
      rw [←f1,coeff_natDegree]
      apply leadingCoeff_ne_zero.mpr
      intro e
      rw [e,natDegree_zero] at f1
      exact (by decide : (0:ℕ)≠4) f1
    exact ne ((totalDegree_le.mp le_rfl) 1 4 (by omega))

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

end Merged_ContactTotalDegree6407

-- merged module TotalDegreeColumns6407
section Merged_TotalDegreeColumns6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402MixedDegree B6402Cofactor
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

abbrev TotalSlots (w W s q T d : ℕ) :=
  {i : Slots w W s q T // grade i.1.val≤ d}

variable {K : Type*} [Field K]

noncomputable def extend (w W s q T d : ℕ) :
    (TotalSlots w W s q T d→ K)→ₗ[K](Slots w W s q T→ K) where
  toFun u i := if h : grade i.1.val≤ d then u ⟨i,h⟩ else 0
  map_add' u v := by
    funext i
    let pos := grade i.1.val≤ d
    change (if h : pos then (u+v) ⟨i,h⟩ else 0) =
      (if h : pos then u ⟨i,h⟩ else 0)+(if h : pos then v ⟨i,h⟩ else 0)
    by_cases h : pos <;> simp [h]
  map_smul' a u := by
    funext i
    let pos := grade i.1.val≤ d
    change (if h : pos then (a • u) ⟨i,h⟩ else 0) =
      a • (if h : pos then u ⟨i,h⟩ else 0)
    by_cases h : pos <;> simp [h]

noncomputable def restrict (w W s q T d : ℕ) :
    (Slots w W s q T→ K)→ₗ[K](TotalSlots w W s q T d→ K) where
  toFun u i := u i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_extend (w W s q T d : ℕ) (u : TotalSlots w W s q T d→ K) :
    restrict w W s q T d (extend w W s q T d u)=u := by
  funext ⟨i,hi⟩
  change (if h : grade i.1.val≤ d then u ⟨i,h⟩ else 0)=u ⟨i,hi⟩
  rw [dif_pos hi]

private theorem decode_zero {w W s q T d : ℕ} (u : TotalSlots w W s q T d→ K)
    (e : KerDIdx w W s) (h : ¬grade e.val≤ d) :
    decode (width q T) (extend w W s q T d u) e=0 := by
  unfold decode
  have ex : (fun t : Fin (width q T e) => extend w W s q T d u ⟨e,t⟩)=0 := by
    funext i
    change (if hi : grade e.val≤ d then u ⟨⟨e,i⟩,hi⟩ else 0)=0
    rw [dif_neg h]
  rw [ex,map_zero]
  rfl

private theorem basis_total {R : Type*} [CommRing R] (e : ℕ×ℕ×ℕ×ℕ) (hr : e.2.1<2) :
    TotalCap (kerDBasisPoly (A:=R) e) (grade e) := by
  rcases e with ⟨k,r,b,a⟩
  change r<2 at hr
  intro l j hj
  apply Polynomial.ext
  intro i
  rw [coeff_kerDBasisPoly k r b a hr,coeff_zero]
  change 2*b+r+k< l+j at hj
  by_cases r0 : r=0
  · rw [if_pos r0]
    have e : ¬ (l=k ∧ j=2*b ∧ i=2*a) := by
      rintro ⟨lh,jh,_⟩
      omega
    rw [if_neg e]
  · rw [if_neg r0]
    have r1 : r=1 := by omega
    have e : ¬ ((l=k ∧ j=2*b+1 ∧ i=2*a) ∨
        (l=k+1 ∧ j=2*b ∧ i=2*a+1)) := by
      rintro (⟨lh,jh,_⟩|⟨lh,jh,_⟩) <;> omega
    rw [if_neg e]

theorem total_source {w W s q T d : ℕ} (hw : 0< w) (u : TotalSlots w W s q T d→ K) :
    totalDegree (source q T (extend w W s q T d u))≤ d := by
  apply totalDegree_le.mpr
  intro k j large
  unfold source
  simp only [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro e _
  by_cases h : grade e.val≤ d
  · simp only [cC,coeff_C_mul]
    have r := ((mem_kerDIdxFinset_iff _ _ _ hw _ _ _ _).mp e.property).1
    rw [basis_total e.val r k j (h.trans_lt large),mul_zero]
  · rw [decode_zero u e h]
    simp [cC]

theorem span_total [CharP K 2] {w W s q T d : ℕ} (hw : 0< w)
    (P : ContactPoly (Polynomial K)) (inv : contactDeriv P=0) (sp : P.natDegree≤ s)
    (wg : wdeg w P≤ W) (seed : mixed q P≤ T) (yc : totalDegree P≤ d) :
    ∃ u : TotalSlots w W s q T d→ K,source q T (extend w W s q T d u)=P := by
  obtain ⟨v,hv⟩ := source_spans hw P inv sp wg seed
  let u := restrict w W s q T d v
  have e : extend w W s q T d u=v := by
    funext i
    change (if hi : grade i.1.val≤ d then v i else 0)=v i
    split_ifs with hi
    · rfl
    · have rd := read_source hw v
      rw [hv] at rd
      rw [←congrFun rd i]
      unfold B6402QuotientSpace.read coord
      have top : d < i.1.val.1+(2*i.1.val.2.2.1+i.1.val.2.1) := by
        unfold grade at hi
        omega
      have e := (totalDegree_le.mp yc) i.1.val.1 _ top
      rw [e]
      simp
  exact ⟨u,by rw [e]; exact hv⟩

noncomputable def totalMultiples (F : ContactPoly (Polynomial K)) (w W s q T d : ℕ) :
    (TotalSlots w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F) (d-totalDegree F)→ K)→ₗ[K]
      (TotalSlots w W s q T d→ K) :=
  (restrict w W s q T d).comp ((multiples F w W s q T).comp
    (extend w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F) (d-totalDegree F)))

theorem proper_total [CharP K 2] (F : ContactPoly (Polynomial K)) (w W s q T d : ℕ)
    (hw : 0< w) (hirr : Irreducible F) (hR : 0< F.natDegree) (inv : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F))
    (u : TotalSlots w W s q T d→ K)
    (outside : u∉LinearMap.range (totalMultiples F w W s q T d)) :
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
  have yd : totalDegree P≤ d-totalDegree F := by
    have hc : totalDegree G≤ d := total_source hw u
    rw [e] at hc
    have add := product_lower F P hirr.ne_zero nc
    omega
  obtain ⟨a,ea⟩ := span_total hw P pD ps pW pT yd
  apply outside
  refine ⟨a,?_⟩
  change restrict w W s q T d
    (B6402QuotientSpace.read w W s q T (F*source q (T-mixed q F) (extend w (W-wdeg w F) (s-F.natDegree) q (T-mixed q F) (d-totalDegree F) a)))=u
  rw [ea,←e,rd]
  exact restrict_extend w W s q T d u

end ProximityPrize.SubmissionBinaryLower.B6407TotalDegree

end Merged_TotalDegreeColumns6407
