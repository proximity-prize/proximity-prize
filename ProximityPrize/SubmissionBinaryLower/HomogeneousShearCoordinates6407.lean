import ProximityPrize.SubmissionBinaryLower.GroupOfGradedShearLine6407
set_option Elab.async false

-- merged module HomogeneousShearBounds6407
section Merged_HomogeneousShearBounds6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6401ContactKerD B6401QuotInterp B6407ScaledShearPullback
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation (priority := high) "X" => Polynomial.X
variable {K : Type*} [Field K] [CharP K 2]

theorem nativeLine_slope {a b : K[X]} (an : a≠0) : (nativeLine a b).natDegree=1 := by
  apply Nat.le_antisymm
  · unfold nativeLine
    apply (natDegree_add_le _ _).trans
    exact max_le (natDegree_mul_le.trans (by simp)) ((natDegree_C _).le.trans (Nat.zero_le _))
  · apply le_natDegree_of_ne_zero
    simpa [nativeLine,coeff_mul_X]

theorem nativeLine_weight (w : ℕ) (hw : 1≤ w) {a : K[X]} (an : a≠0) :
    wdeg w (nativeLine a a.derivative)=w-1+a.natDegree := by
  have e : nativeLine a a.derivative=pullback a cR := by rw [pb_r]; simp only [nativeLine,cR,cY,←C_mul]
  apply Nat.le_antisymm
  · rw [e]
    exact (weight_pullback w hw a cR).trans (by
      have h := r_weight (w+a.natDegree) (K:=K)
      omega)
  · have cn : a.coeff a.natDegree≠0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr an
    have c : ((((nativeLine a a.derivative).coeff 1).coeff 0).coeff a.natDegree)≠0 := by
      simpa [nativeLine,coeff_mul_X] using cn
    have h := (wdeg_le_iff w _ _).mp le_rfl 1 0 a.natDegree c
    omega

theorem nativeLine_invariant (a : K[X]) :
    contactDeriv (nativeLine a a.derivative)=0 := by
  have e : nativeLine a a.derivative=pullback a cR := by rw [pb_r]; simp only [nativeLine,cR,cY,←C_mul]
  rw [e,commutes_contact a (derivative_twice_zero a),contactDeriv_cR,map_zero]

/-- A nonzero homogeneous part of a sheared invariant factors into the
specified power of the line and an invariant of the smaller native bounds. -/
theorem native_piece_quotient {a : K[X]} (an : a≠0) (ab : IsCoprime a a.derivative)
    {P : ContactPoly K} (d J w W s : ℕ) (hw : 1≤ w) (H : Homogeneous d P)
    (ne : P≠0) (inv : contactDeriv P=0) (wt : wdeg w P≤ W) (sl : P.natDegree≤ s)
    (cap : ∀ k,((shift (algebraMap K[X] (RatFunc K) a.derivative /
      algebraMap K[X] (RatFunc K) a) (localize P)).coeff k).natDegree≤ J) :
    ∃ Q : ContactPoly K, Homogeneous (d-(d-J)) Q ∧ contactDeriv Q=0 ∧
      Q.natDegree≤ s-(d-J) ∧ wdeg w Q≤ W-(d-J)*(w-1+a.natDegree) ∧
      (d-J)*(w-1+a.natDegree)≤ W ∧ d-J≤ s ∧
      P=nativeLine a a.derivative^(d-J)*Q := by
  obtain ⟨Q,hQ,e⟩ := homogeneous_sheared_factor an ab d J H cap
  have Ln : nativeLine a a.derivative≠0 := by
    intro z
    have h := nativeLine_slope (b:=a.derivative) an
    rw [z,natDegree_zero] at h
    contradiction
  have qn : Q≠0 := fun z => ne (by rw [e,z,mul_zero])
  have Ln' := pow_ne_zero (d-J) Ln
  have wi : wdeg w (nativeLine a a.derivative^(d-J))=(d-J)*(w-1+a.natDegree) := by
    have eq (n : ℕ) : wdeg w (nativeLine a a.derivative^n)=n*(w-1+a.natDegree) := by
      induction n with
      | zero =>
        simp only [pow_zero,zero_mul]
        apply Nat.eq_zero_of_le_zero
        apply (wdeg_le_iff _ _ _).mpr
        intro k j i h
        have kz : k=0 := by by_contra nk; simp [coeff_one,nk] at h
        subst k
        have jz : j=0 := by by_contra nj; simp [coeff_one,nj] at h
        subst j
        have iz : i=0 := by by_contra ni; simp [coeff_one,ni] at h
        simp [iz]
      | succ n ih =>
        rw [pow_succ,wdeg_mul w (pow_ne_zero _ Ln) Ln,ih,nativeLine_weight w hw an,Nat.succ_mul]
    exact eq _
  rw [e,wdeg_mul w Ln' qn,wi] at wt
  rw [e,natDegree_mul Ln' qn,natDegree_pow,nativeLine_slope an,mul_one] at sl
  have LI : contactDeriv (nativeLine a a.derivative^(d-J))=0 := by
    exact contactDeriv_pow _ _ (nativeLine_invariant a)
  have qi : contactDeriv Q=0 := by
    rw [e,contactDeriv_mul,LI,zero_mul,zero_add] at inv
    exact (mul_eq_zero.mp inv).resolve_left Ln'
  exact ⟨Q,hQ,qi,by omega,by omega,by omega,by omega,e⟩

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearBounds6407

-- merged module HomogeneousPieces6407
section Merged_HomogeneousPieces6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6401ContactKerD
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation "PP" R => Polynomial (Polynomial R)

section Ring
variable {R : Type*} [CommRing R]

noncomputable def piece (d : ℕ) (P : PP R) : PP R :=
  homogenize d (∑ k∈Finset.range (d+1),monomial k ((P.coeff k).coeff (d-k)))

theorem piece_coeff (d k j : ℕ) (P : PP R) :
    ((piece d P).coeff k).coeff j=if k+j=d then (P.coeff k).coeff j else 0 := by
  unfold piece
  rw [homogenize_coeff]
  split_ifs with h
  · simp only [finsetSum_coeff,coeff_monomial,Finsupp.single_apply]
    rw [Finset.sum_eq_single k]
    · simp [show d-k=j by omega]
    · intro i _ ne
      simp [ne]
    · intro hn
      exact False.elim (hn (Finset.mem_range.mpr (by omega)))
  · rfl

theorem piece_homogeneous (d : ℕ) (P : PP R) : Homogeneous d (piece d P) :=
  homogeneous_homogenize _ _

theorem piece_of_homogeneous {P : PP R} {d : ℕ} (h : Homogeneous d P) :
    piece d P=P := by
  ext k j
  rw [piece_coeff]
  split_ifs with e
  · rfl
  · exact (h k j e).symm

theorem piece_sum (P : PP R) (T : ℕ)
    (bound : ∀ k j,k+j> T → (P.coeff k).coeff j=0) :
    (∑ d∈Finset.range (T+1),piece d P)=P := by
  ext k j
  simp only [finsetSum_coeff,piece_coeff]
  by_cases h : k+j≤ T
  · rw [Finset.sum_eq_single (k+j)]
    · simp
    · intro i _ ne
      simp [Ne.symm ne]
    · intro hn
      exact False.elim (hn (Finset.mem_range.mpr (by omega)))
  · rw [bound k j (by omega)]
    apply Finset.sum_eq_zero
    intro d hd
    have le : d≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    simp [show k+j≠d by omega]

end Ring

section Contact
variable {K : Type*} [CommRing K]

theorem piece_contact (P : ContactPoly K) (d : ℕ) :
    contactDeriv (piece d P)=piece d (contactDeriv P) := by
  apply Polynomial.ext
  intro k
  apply Polynomial.ext
  intro j
  rw [piece_coeff]
  cases k with
  | zero =>
    simp only [coeff_contactDeriv,ite_true,add_zero,coeff_dXBi,piece_coeff,zero_add]
    split_ifs <;> simp [*]
  | succ k =>
    simp only [coeff_contactDeriv,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,
      coeff_add,coeff_dXBi,coeff_derivative,piece_coeff]
    have e : k+(j+1)=d ↔ k+1+j=d := by omega
    by_cases h : k+1+j=d
    · have he := e.mpr h
      rw [if_pos h,if_pos h,if_pos he]
    · have he : ¬ k+(j+1)=d := fun hh => h (e.mp hh)
      rw [if_neg h,if_neg h,if_neg he,derivative_zero,zero_mul,add_zero]

theorem piece_weight (w : ℕ) (P : ContactPoly K) (d : ℕ) :
    wdeg w (piece d P)≤ wdeg w P := by
  apply (wdeg_le_iff _ _ _).mpr
  intro k j i ne
  apply (wdeg_le_iff _ _ _).mp le_rfl k j i
  rw [piece_coeff] at ne
  split_ifs at ne
  · exact ne
  · exact (ne (coeff_zero i)).elim

theorem piece_slope (P : ContactPoly K) (d : ℕ) :
    (piece d P).natDegree≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  ext j
  rw [piece_coeff,coeff_eq_zero_of_natDegree_lt hk,coeff_zero]
  simp

end Contact

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousPieces6407

-- merged module HomogeneousShearDecompose6407
section Merged_HomogeneousShearDecompose6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6401ContactKerD B6401QuotInterp
open scoped BigOperators Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
local notation "PP" R => Polynomial (Polynomial R)
local notation (priority := high) "X" => Polynomial.X

section Ring
variable {R : Type*} [CommRing R]

theorem piece_homogeneous_eq {P : PP R} {d : ℕ} (h : Homogeneous d P) (e : ℕ) :
    piece e P=if e=d then P else 0 := by
  by_cases eq : e=d
  · subst e
    rw [if_pos rfl,piece_of_homogeneous h]
  · rw [if_neg eq]
    ext k j
    rw [piece_coeff]
    split_ifs with a
    · rw [h k j (by omega)]
      simp
    · simp

theorem piece_map_sum {ι : Type*} (S : Finset ι) (f : ι→ PP R) (d : ℕ) :
    piece d (∑ i∈S,f i)=∑ i∈S,piece d (f i) := by
  ext k j
  by_cases h : k+j=d <;> simp [piece_coeff,finsetSum_coeff,h]

end Ring
section Field
variable {K : Type*} [Field K] [CharP K 2]
private noncomputable abbrev loc : K[X]→+*RatFunc K := algebraMap K[X] (RatFunc K)

theorem shift_piece {P : ContactPoly K} (r : RatFunc K) (e T : ℕ) (le : e≤ T)
    (support : ∀ k j,k+j> T → (P.coeff k).coeff j=0) :
    shift r (localize (piece e P))=piece e (shift r (localize P)) := by
  conv_rhs => rw [←piece_sum P T support]
  rw [map_sum,map_sum,piece_map_sum]
  rw [Finset.sum_eq_single e]
  · exact (piece_of_homogeneous (homogeneous_shift
      (homogeneous_localize (piece_homogeneous e P)) r)).symm
  · intro d _ ne
    rw [piece_homogeneous_eq (homogeneous_shift (homogeneous_localize (piece_homogeneous d P)) r),
      if_neg (Ne.symm ne)]
  · exact fun hn => False.elim (hn (Finset.mem_range.mpr (by omega)))

theorem sheared_piece_cap {P : ContactPoly K} (r : RatFunc K) (J e T : ℕ) (le : e≤ T)
    (support : ∀ k j,k+j> T → (P.coeff k).coeff j=0)
    (cap : ∀ k,((shift r (localize P)).coeff k).natDegree≤ J) :
    ∀ k,((shift r (localize (piece e P))).coeff k).natDegree≤ J := by
  rw [shift_piece r e T le support]
  intro k
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [piece_coeff,coeff_eq_zero_of_natDegree_lt ((cap k).trans_lt hj)]
  simp

theorem total_bound_of_weight (w W : ℕ) (hw : 1< w) {P : ContactPoly K} (wt : wdeg w P≤ W) :
    ∀ k j,k+j> W → (P.coeff k).coeff j=0 := by
  intro k j gt
  ext i
  rw [coeff_zero]
  by_contra nz
  have deg := (wdeg_le_iff _ _ _).mp wt k j i nz
  have h₁ := Nat.mul_le_mul_left k (show 1≤ w-1 by omega)
  have h₂ := Nat.mul_le_mul_left j (show 1≤ w by omega)
  simp only [Nat.mul_one] at h₁ h₂
  omega

/-- Decomposition of an invariant satisfying a rational shear cap into
integral powers of the primitive line, with native slope and spatial budgets. -/
theorem native_sheared_decomposition {a : K[X]} (an : a≠0) (ab : IsCoprime a a.derivative)
    (w W s J : ℕ) (hw : 1< w) {P : ContactPoly K}
    (inv : contactDeriv P=0) (wt : wdeg w P≤ W) (sl : P.natDegree≤ s)
    (cap : ∀ k,((shift (loc a.derivative / loc a) (localize P)).coeff k).natDegree≤ J) :
    ∃ Q : ℕ→ ContactPoly K,
      (∀ d≤ W,Homogeneous (d-(d-J)) (Q d) ∧ contactDeriv (Q d)=0 ∧
        (Q d).natDegree≤ s-(d-J) ∧ wdeg w (Q d)≤ W-(d-J)*(w-1+a.natDegree) ∧
        (Q d≠0 → (d-J)*(w-1+a.natDegree)≤ W ∧ d-J≤ s) ∧
        piece d P=nativeLine a a.derivative^(d-J)*Q d) ∧
      (∑ d∈Finset.range (W+1),nativeLine a a.derivative^(d-J)*Q d)=P := by
  have support := total_bound_of_weight w W hw wt
  have each (d : ℕ) : ∃ Q : ContactPoly K, d≤ W →
      Homogeneous (d-(d-J)) Q ∧ contactDeriv Q=0 ∧
        Q.natDegree≤ s-(d-J) ∧ wdeg w Q≤ W-(d-J)*(w-1+a.natDegree) ∧
        (Q≠0 → (d-J)*(w-1+a.natDegree)≤ W ∧ d-J≤ s) ∧
        piece d P=nativeLine a a.derivative^(d-J)*Q := by
    by_cases dh : d≤ W
    · by_cases hz : piece d P=0
      · refine ⟨0,fun _ => ⟨?_,?_,?_,?_,?_,?_⟩⟩
        · intro k j _
          simp
        · simp [contactDeriv]
        · simp
        · simp [wdeg]
        · simp
        · simp [hz]
      have pi : contactDeriv (piece d P)=0 := by
        rw [piece_contact,inv]
        ext k j
        simp [piece_coeff]
      obtain ⟨Q,hQ,qi,qs,qw,sw,ss,e⟩ := native_piece_quotient an ab d J w W s hw.le
        (piece_homogeneous d P) hz pi ((piece_weight w P d).trans wt)
        ((piece_slope P d).trans sl) (sheared_piece_cap _ J d W dh support cap)
      exact ⟨Q,fun _ => ⟨hQ,qi,qs,qw,fun _ => ⟨sw,ss⟩,e⟩⟩
    · exact ⟨0,fun h => (dh h).elim⟩
  choose Q q using each
  refine ⟨Q,q,?_⟩
  calc
    _ = ∑ d∈Finset.range (W+1),piece d P := by
      apply Finset.sum_congr rfl
      intro d hd
      exact (q d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))).2.2.2.2.2.symm
    _ = P := piece_sum P W support

end Field

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearDecompose6407

-- merged module HomogeneousShearBasis6407
section Merged_HomogeneousShearBasis6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6401ContactKerD B6401QuotInterp
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K : Type*} [Field K] [CharP K 2]

def grade (e : ℕ×ℕ×ℕ×ℕ) : ℕ := e.1+(2*e.2.2.1+e.2.1)

theorem homogeneous_kerDBasis (e : ℕ×ℕ×ℕ×ℕ) (r : e.2.1<2) :
    Homogeneous (grade e) (kerDBasisPoly (A:=K) e) := by
  rcases e with ⟨k,r',b,a⟩
  change r'<2 at r
  intro j i ne
  ext x
  rw [coeff_zero,coeff_kerDBasisPoly _ _ _ _ r]
  split_ifs with rzero one two
  · obtain ⟨rfl,rfl,rfl⟩ := one
    exfalso
    have zr : r'=0 := rzero
    exact ne (by simp [grade,zr])
  · rfl
  · exfalso
    rcases two with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp [grade] at ne <;> omega
  · rfl

theorem pivot_coord {w W s : ℕ} (hw : 0< w) (c : KerDIdx w W s→ K)
    (e : KerDIdx w W s) :
    ((((∑ e : KerDIdx w W s,cC (c e)*kerDBasisPoly e.val).coeff e.val.1).coeff
      (2*e.val.2.2.1+e.val.2.1)).coeff (2*e.val.2.2.2))=c e := by
  obtain ⟨⟨k,r,b,a⟩,he⟩ := e
  have rr := ((mem_kerDIdxFinset_iff w W s hw k r b a).mp he).1
  have rCases : r=0 ∨ r=1 := by omega
  rcases rCases with rfl|rfl
  · simp only [Nat.add_zero]
    rw [coeff_sum_kerDBasisPoly hw]
    simpa [he]
  · rw [coeff_sum_kerDBasisPoly hw]
    have hmod1 : (2*b+1)%2=1 := by omega
    have hmod2 : (2*a)%2=0 := by omega
    have hdiv1 : (2*b+1)/2=b := by omega
    have hdiv2 : (2*a)/2=a := by omega
    simpa [hmod1,hmod2,hdiv1,hdiv2,he]

/-- Native invariant coordinates of a homogeneous polynomial vanish outside
its own total degree, so each quotient piece uses just one diagonal of the
standard contact basis. -/
theorem homogeneous_native_coords {w W s d : ℕ} (hw : 1≤ w) {P : ContactPoly K}
    (hom : Homogeneous d P) (inv : contactDeriv P=0) (sl : P.natDegree≤ s) (wt : wdeg w P≤ W) :
    ∃! c : KerDIdx w W s→ K,
      (∀ e,grade e.val≠d → c e=0) ∧
      P=∑ e : KerDIdx w W s,cC (c e)*kerDBasisPoly e.val := by
  obtain ⟨c,e,uniq⟩ := (mem_kerD_iff_exists_unique_coords hw P).mp ⟨inv,sl,wt⟩
  refine ⟨c,⟨?_,e⟩,fun other h => uniq other h.2⟩
  intro i ne
  rw [←pivot_coord (by omega) c i,←e,hom _ _ ne,coeff_zero]

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearBasis6407

-- merged module HomogeneousShearCoordinates6407
section Merged_HomogeneousShearCoordinates6407
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

open Polynomial B6401ContactKerD B6401QuotInterp
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {K : Type*} [Field K] [CharP K 2]

def cut (J d : ℕ) : ℕ := d-J

def tax (w t J d : ℕ) : ℕ := cut J d*(w-1+t)

abbrev Diagonal (w W s J t d : ℕ) :=
  KerDIdx w (W-tax w t J d) (s-cut J d)

noncomputable def nativeCombination (w W s : ℕ) (c : KerDIdx w W s→ K) : ContactPoly K :=
  ∑ e,cC (c e)*kerDBasisPoly e.val

theorem nativeCombination_homogeneous {w W s d : ℕ} (hw : 0< w) (c : KerDIdx w W s→ K)
    (support : ∀ e,grade e.val≠d → c e=0) : Homogeneous d (nativeCombination w W s c) := by
  apply homogeneous_sum
  intro e _
  have r := ((mem_kerDIdxFinset_iff w W s hw _ _ _ _).mp e.property).1
  by_cases h : grade e.val=d
  · have hc : Homogeneous 0 (cC (c e) : ContactPoly K) := by
      simpa [cC] using homogeneous_monomial (C (c e)) 0 0
    have hB : Homogeneous d (kerDBasisPoly (A:=K) e.val) := h ▸ homogeneous_kerDBasis e.val r
    simpa only [Nat.zero_add] using homogeneous_mul hc hB
  · rw [support e h]
    intro k j _
    simp [cC]

/-- The exact diagonal KerD coordinate normal form for a sheared invariant.
Only legally taxed slices and basis slots on the requisite residual
degree diagonal can have nonzero coordinates. -/
theorem native_sheared_coords {a : K[X]} (an : a≠0) (ab : IsCoprime a a.derivative)
    (w W s J : ℕ) (hw : 1< w) {P : ContactPoly K}
    (inv : contactDeriv P=0) (wt : wdeg w P≤ W) (sl : P.natDegree≤ s)
    (cap : ∀ k,((shift (algebraMap K[X] (RatFunc K) a.derivative /
      algebraMap K[X] (RatFunc K) a) (localize P)).coeff k).natDegree≤ J) :
    ∃! c : (d : Fin (W+1))→ Diagonal w W s J a.natDegree d→ K,
      (∀ d e,grade e.val≠d.val-cut J d.val ∨ W< tax w a.natDegree J d.val ∨ s< cut J d.val → c d e=0) ∧
      P=∑ d : Fin (W+1),nativeLine a a.derivative^(cut J d.val)*
        nativeCombination w (W-tax w a.natDegree J d.val) (s-cut J d.val) (c d) := by
  obtain ⟨Q,q,total⟩ := native_sheared_decomposition an ab w W s J hw inv wt sl cap
  have each (d : Fin (W+1)) : ∃! c : Diagonal w W s J a.natDegree d→ K,
      (∀ e,grade e.val≠d.val-cut J d.val → c e=0) ∧
        Q d=nativeCombination w (W-tax w a.natDegree J d.val) (s-cut J d.val) c := by
    obtain ⟨hom,qi,qs,qw,_,_⟩ := q d (Nat.lt_succ_iff.mp d.isLt)
    exact homogeneous_native_coords hw.le hom qi qs qw
  have each' (d : Fin (W+1)) := (each d).exists
  choose c hc using each'
  have hc0 (d : Fin (W+1)) (e : Diagonal w W s J a.natDegree d)
      (bad : grade e.val≠d.val-cut J d.val ∨ W< tax w a.natDegree J d.val ∨ s< cut J d.val) : c d e=0 := by
    rcases bad with bad|bad|bad
    · exact (hc d).1 e bad
    all_goals
      have zero : Q d=0 := by
        by_contra nz
        have legal := (q d (Nat.lt_succ_iff.mp d.isLt)).2.2.2.2.1 nz
        unfold tax cut at bad
        omega
      have zeroCoord : c d=(fun _=>0) := (each d).unique (hc d)
        ⟨by simp,by simp [nativeCombination,zero,cC]⟩
      exact congrFun zeroCoord e
  have eP : P=∑ d : Fin (W+1),nativeLine a a.derivative^(cut J d.val)*
        nativeCombination w (W-tax w a.natDegree J d.val) (s-cut J d.val) (c d) := by
    calc
      _ = ∑ d : Fin (W+1),nativeLine a a.derivative^(cut J d.val)*Q d.val := by
        let f (d : ℕ) := nativeLine a a.derivative^(cut J d)*Q d
        change P=∑ d : Fin (W+1),f d.val
        rw [Fin.sum_univ_eq_sum_range f]
        exact total.symm
      _ = _ := Finset.sum_congr rfl (fun d _ => congrArg (_ * ·) (hc d).2)
  refine ⟨c,⟨hc0,eP⟩,?_⟩
  intro b hb
  funext d
  let term (z : (d : Fin (W+1))→ Diagonal w W s J a.natDegree d→ K) (i : Fin (W+1)) :=
    nativeLine a a.derivative^(cut J i.val)*
      nativeCombination w (W-tax w a.natDegree J i.val) (s-cut J i.val) (z i)
  have extract (z : (d : Fin (W+1))→ Diagonal w W s J a.natDegree d→ K)
      (sup : ∀ i j,grade j.val≠i.val-cut J i.val → z i j=0) :
      piece d.val (∑ i,term z i)=term z d := by
    have h (i : Fin (W+1)) : Homogeneous i.val (term z i) := by
      have e : cut J i.val+(i.val-cut J i.val)=i.val := Nat.add_sub_of_le (Nat.sub_le _ _)
      have h0 := homogeneous_pow (nativeLine_homogeneous a a.derivative) (cut J i.val)
      have h1 := nativeCombination_homogeneous (show 0< w by omega) (z i) (sup i)
      simpa only [Nat.mul_one,e] using homogeneous_mul h0 h1
    rw [piece_map_sum,Finset.sum_eq_single d]
    · exact piece_of_homogeneous (h d)
    · intro i _ ne
      rw [piece_homogeneous_eq (h i),if_neg (fun eq => ne (Fin.ext eq.symm))]
    · simp
  have eb : piece d.val P=term b d := by
    calc
      _ = piece d.val (∑ i,term b i) := congrArg (piece d.val) hb.2
      _ = _ := extract b (fun i j h => hb.1 i j (Or.inl h))
  have ec : piece d.val P=term c d := by
    calc
      _ = piece d.val (∑ i,term c i) := congrArg (piece d.val) eP
      _ = _ := extract c (fun i j h => (hc i).1 j h)
  have line_ne : nativeLine a a.derivative≠0 := by
    intro hz
    have r := nativeLine_slope (b:=a.derivative) an
    rw [hz,natDegree_zero] at r
    contradiction
  have same := mul_left_cancel₀ (pow_ne_zero (cut J d.val) line_ne)
    (show term b d=term c d from eb.symm.trans ec)
  exact (each d).unique ⟨fun j h => hb.1 d j (Or.inl h),(hc d).2.trans same.symm⟩ (hc d)

end ProximityPrize.SubmissionBinaryLower.B6407HomogeneousShear

end Merged_HomogeneousShearCoordinates6407
