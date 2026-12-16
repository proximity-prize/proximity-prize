import ProximityPrize.SubmissionBinaryLower.SeedCoordinates
import ProximityPrize.SubmissionBinaryLower.QuotientDimension
import ProximityPrize.SubmissionBinaryLower.GroupOfPrimaryContact
import ProximityPrize.SubmissionBinaryLower.GroupOfExceptionalSupport
import ProximityPrize.SubmissionBinaryLower.B6401ResLineOrd
import ProximityPrize.SubmissionBinaryLower.GroupOfP64C7Residual

-- Source unit QuotientSpace.lean
section UnitOfQuotientSpace
set_option Elab.async false

/-! A kernel vector outside the seed-bounded multiple space gives a
proper slope resultant over the generic seed field. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402QuotientSpace

open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402Cofactor B6402SeedCoordinates B6402QuotientDimension
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K : Type*} [Field K]

abbrev Slots (wY W s q T : ℕ) := Indices (width (wY:=wY) (W:=W) (s:=s) q T)
local notation "CP" => ContactPoly (Polynomial K)

noncomputable def read (wY W s q T : ℕ) (p : CP) (j : Slots wY W s q T) : K :=
  (coord p j.1).coeff j.2.val

theorem read_source {wY W s q T : ℕ} (hw : 0< wY) (u : Slots wY W s q T → K) :
    read wY W s q T (source q T u) = u := by
  funext j
  unfold read source
  rw [coord_sum hw]
  exact decode_coeff _ _ _ _

private theorem read_add (wY W s q T : ℕ) (p g : CP) :
    read wY W s q T (p+g) = read wY W s q T p + read wY W s q T g := by
  funext j
  simp [read,coord]

private theorem read_smul (wY W s q T : ℕ) (a : K) (p : CP) :
    read wY W s q T (cC (C a)*p) = a • read wY W s q T p := by
  funext j
  simp [read,coord,cC,coeff_C_mul]

noncomputable def multiples (f : CP) (wY W s q T : ℕ) :
    (Slots wY (W-wdeg wY f) (s-f.natDegree) q (T-mixed q f) → K) →ₗ[K] (Slots wY W s q T → K) where
  toFun u := read wY W s q T (f * source q (T-mixed q f) u)
  map_add' u v := by rw [source_add,mul_add,read_add]
  map_smul' a u := by
    rw [source_smul,mul_left_comm f _ _,read_smul]; rfl

theorem proper_resultant [CharP K 2] (f : CP) (wY W s q T : ℕ) (hw : 0< wY)
    (hirr : Irreducible f) (hR : 0< f.natDegree) (dF : contactDeriv f=0)
    (hirrK : Irreducible (liftCRat f))
    (u : Slots wY W s q T → K) (outside : u ∉ LinearMap.range (multiples f wY W s q T)) :
    resultant f (source q T u) f.natDegree s ≠ 0 := by
  classical
  let G := source q T u
  obtain ⟨gD,gs,gW,gT⟩ := source_bounds hw u
  have eg : read wY W s q T G = u := read_source hw u
  have gne : G ≠ 0 := by
    intro h
    have hu : u=0 := by rw [←eg,h]; funext j; simp [read,coord]
    exact outside (hu ▸ Submodule.zero_mem _)
  apply resultant_ne_zero_of_not_dvd f G f.natDegree s hirrK rfl hR gs gne
  rintro ⟨c,h⟩
  obtain ⟨p,hp,pD,ps,pW,pT⟩ := bounded_cofactor hirr hR gne dF gD q T wY W s gs gW gT ⟨c,h⟩
  obtain ⟨v,hv⟩ := source_spans hw p pD ps pW pT
  apply outside
  refine ⟨v,?_⟩
  change read wY W s q T (f*source q (T-mixed q f) v)=u
  rw [hv,←hp,eg]

end ProximityPrize.SubmissionBinaryLower.B6402QuotientSpace
end UnitOfQuotientSpace

-- Source unit PrimarySystem.lean
section UnitOfPrimarySystem
set_option Elab.async false

/-! The primary quotient interpolation matrix, including the local multiplier
columns and every tested seed coefficient at each site. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402PrimarySystem
open Polynomial B6401ContactKerD B6401QuotInterp B6402SeedCoordinates
open B6402FilteredJets B6402ProductJets B6402PrimaryContact B6402QuotientSpace
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {K : Type*} [Field K]

def localWidth {m s : ℕ} (q T : ℕ) (j : LocalBasisIdx m s) := T+1-q*localWeight j.1

abbrev Seeds (m s q T : ℕ) := Indices (localWidth (m:=m) (s:=s) q T)
abbrev Global (K : Type*) (w W s q T : ℕ) := Slots w W s q T → K
abbrev Aux (K : Type*) {ι : Type*} (m k : ι → ℕ) (s d q T H : ℕ) :=
  (i : ι) → Seeds (m i-k i) (s-d) q (T-H) → K
abbrev Rows (K : Type*) {ι : Type*} (m : ι → ℕ) (s q T : ℕ) :=
  (i : ι) → Seeds (m i) s q T → K

noncomputable def pairing {α : Type*} [Fintype α] (l : α → ℕ) (entry : α → K[X]) :
    (Indices l → K) →ₗ[K] K[X] where
  toFun u := ∑ j, decode l u j * entry j
  map_add' u v := by simp only [decode_add,add_mul,Finset.sum_add_distrib]
  map_smul' c u := by simp only [decode_smul,mul_assoc,← Finset.mul_sum,Polynomial.smul_eq_C_mul]; rfl

variable {ι : Type*} {w W WF s d q T H : ℕ}
variable (m k : ι → ℕ) (x : ι → K) (y : ι → K[X]) (fc : KerDIdx w WF d → K[X])

noncomputable def primary :
    (Global K w W s q T × Aux K m k s d q T H) →ₗ[K] Rows K m s q T :=
  LinearMap.pi fun i => LinearMap.pi fun r =>
    (lcoeff K r.2.val).comp
      (((pairing (width q T) (fun e : KerDIdx w W s => kerDLocalNF (m i) s (C (x i)) (y i) e.1 r.1)).comp
          (LinearMap.fst K _ _)) -
       ((pairing (localWidth q (T-H)) (fun a : LocalBasisIdx (m i-k i) (s-d) =>
          prodLocalNF (C (x i)) (y i) fc a.1 r.1)).comp
          ((LinearMap.proj i).comp (LinearMap.snd K _ _))))

noncomputable def localized {l t : ℕ} (x : K) (y : K[X])
    (p : KerDIdx w l t → K[X]) : LocalPoly (Polynomial K) :=
  ∑ e, locC (p e) * kerDLocalPoly (C x) y e.1

noncomputable def multiplier {m s : ℕ} (p : LocalBasisIdx m s → K[X]) : LocalPoly (Polynomial K) :=
  ∑ j, locC (p j)*localBasisElem j.1

theorem kernel_contact [CharP K 2] (hw : 0< w) (hd : d≤ s) (hH : H≤ T)
    (hy : ∀ i, (y i).natDegree≤ q)
    (hf : B6402MixedDegree.mixed q (∑ e, cC (fc e)*kerDBasisPoly e.1) ≤ H)
    (u : Global K w W s q T × Aux K m k s d q T H)
    (hu : primary m k x y fc u=0) (i : ι) :
    twOrdGE (localized (x i) (y i) (decode (width q T) u.1) -
      localized (x i) (y i) fc * multiplier (decode (localWidth q (T-H)) (u.2 i))) (m i) := by
  apply congruence_of_filtered_rows hw hd (x i) (y i) (hy i) hH fc _ _ hf
  · exact fun e => decode_with_grade (fun j : KerDIdx w W s => q*grade j.1) T u.1 e
  · exact fun e => decode_with_grade (fun j : LocalBasisIdx (m i-k i) (s-d) => q*localWeight j.1) (T-H) (u.2 i) e
  · intro j n hn
    have hn' : n < localWidth q T j := by unfold localWidth; omega
    exact congrFun (congrFun hu i) ⟨j,n,hn'⟩

theorem decode_zero {α : Type*} (l : α → ℕ) (i : α) : decode (K:=K) l 0 i = 0 := by
  unfold decode
  change ((degreeLTEquiv K (l i)).symm 0).val=0
  simp

theorem zero_aux [CharP K 2] (hw : 0< w) (hd : d≤ s) (hH : H≤ T)
    (hy : ∀ i, (y i).natDegree≤ q)
    (hf : B6402MixedDegree.mixed q (∑ e, cC (fc e)*kerDBasisPoly e.1) ≤ H)
    (ord : ∀ i, twOrdGE (localized (x i) (y i) fc) (k i))
    (exactOrd : ∀ i, ∃ a b, a+b=k i ∧ twCoeff (localized (x i) (y i) fc) a b ≠ 0)
    (u : Global K w W s q T × Aux K m k s d q T H)
    (hu : primary m k x y fc u=0) (hz : u.1=0) : u.2=0 := by
  funext i r
  have hc := kernel_contact m k x y fc hw hd hH hy hf u hu i
  rw [hz] at hc
  have hg : localized (x i) (y i) (decode (width (wY:=w) (W:=W) (s:=s) q T) (0 : Slots w W s q T → K))=0 := by
    simp [localized,decode_zero,locC]
  rw [hg] at hc
  have hprod := twOrdGE_sub (twOrdGE_of_zero (A:=Polynomial K) (m i)) hc
  rw [sub_sub_cancel (G:=LocalPoly (Polynomial K))] at hprod
  have h := multiplier_unique (decode (localWidth q (T-H)) (u.2 i)) (ord i) (exactOrd i) hprod r.1
  have hz' := congrArg (fun p : K[X] => p.coeff r.2.val) h
  cases r
  simpa only [decode_coeff,coeff_zero,Pi.zero_apply] using hz'

end ProximityPrize.SubmissionBinaryLower.B6402PrimarySystem
end UnitOfPrimarySystem

-- Source unit LocalSupport.lean
section UnitOfLocalSupport
set_option Elab.async false

-- merged module ExceptionalInterpolation
section Merged_ExceptionalInterpolation
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6402ExceptionalInterpolation
open Polynomial P64Found B6401ContactKerD B6401QuotInterp B6402SeedCoordinates B6402QuotientSpace
open B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402ExceptionalFibres
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {K : Type*} [Field K]
noncomputable local instance : CommRing (Polynomial K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial K)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Fibre K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing ((Fibre K)[X]) := AddMonoidAlgebra.commRing

abbrev ACols (K : Type*) (s J T H d b : ℕ) := B6402ExceptionalSystem.Aux K b (auxBox s J T H d)
abbrev Eqs (K : Type*) (s J T H b : ℕ) := B6402ExceptionalSystem.Aux K b (testBox s J T H)

noncomputable def localSource {w W s q T : ℕ} (x : K) (y : K[X]) :
    Global K w W s q T →ₗ[K] (Fibre K)[X] where
  toFun u := localized x y (decode (width q T) u)
  map_add' u v := by simp only [localized,decode_add,locC,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [localized,decode_smul,locC,map_mul,mul_assoc,←Finset.mul_sum]
    rw [Algebra.smul_def]; rfl

variable {U : Type*} [AddCommGroup U] [Module K U]
variable {s J T H d b : ℕ}

noncomputable def quotient (i : ℕ) : (U × ACols K s J T H d b) →ₗ[K] Fibre K :=
  if hi : i< b then
    (comb3 (auxBox s J T H d i)).comp ((LinearMap.proj (⟨i,hi⟩ : Fin b)).comp (LinearMap.snd K _ _))
  else 0

noncomputable def tests (F : (Fibre K)[X]) (a L : Fibre K) (g : U →ₗ[K] (Fibre K)[X]) :
    (U × ACols K s J T H d b) →ₗ[K] Eqs K s J T H b :=
  equations F a L (g.comp (LinearMap.fst K _ _)) quotient b (testBox s J T H)

theorem quotient_bounds (u : U × ACols K s J T H d b) (i : ℕ) (hi : i< b) :
    Bounds (quotient i u) (s+3*i) (J+5*i-d) (T+i*H-H) := by
  apply (in_box _ _ _ _).mp
  rw [quotient,dite_eq_left hi]
  change comb3 (auxBox s J T H d i) (u.2 ⟨i,hi⟩) ∈ supp (auxBox s J T H d i)
  exact comb3_mem_supp _ _

theorem detects (F : (Fibre K)[X]) (a L : Fibre K) (g : U →ₗ[K] (Fibre K)[X])
    (v : U × ACols K s J T H d b) (hH : H≤ T) (hd : d≤ J)
    (hF : ∀ j, Bounds (F.coeff (j+1)) (3*(j+1)) 5 H)
    (ha : Bounds a 0 5 0) (hL : Bounds L 0 d H)
    (hG : ∀ j, Bounds ((g v.1).coeff j) (s+3*j) J T)
    (zero : tests F a L g v=0) : remainderConditions F a L b (g v.1) :=
  by
    let gg := g.comp (LinearMap.fst K U (ACols K s J T H d b))
    let qq := quotient (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
    have cov := covered F a L gg qq v s J T H d b hH hd hF ha hL hG (quotient_bounds v)
    exact kernel_remainder F a L gg qq b (testBox s J T H) v cov zero

theorem unique_aux (F : (Fibre K)[X]) (a L : Fibre K) (g : U →ₗ[K] (Fibre K)[X])
    (v : U × ACols K s J T H d b) (hH : H≤ T) (hd : d≤ J) (hLne : L≠0)
    (hF : ∀ j, Bounds (F.coeff (j+1)) (3*(j+1)) 5 H)
    (ha : Bounds a 0 5 0) (hL : Bounds L 0 d H)
    (hG : ∀ j, Bounds ((g v.1).coeff j) (s+3*j) J T)
    (zero : tests F a L g v=0) (hg : g v.1=0) : v.2=0 := by
  funext i c
  let gg := g.comp (LinearMap.fst K U (ACols K s J T H d b))
  let qq := quotient (K:=K) (U:=U) (s:=s) (J:=J) (T:=T) (H:=H) (d:=d) (b:=b)
  have cov := covered F a L gg qq v s J T H d b hH hd hF ha hL hG (quotient_bounds v)
  have hz := zero_quotients F a L hLne gg qq b (testBox s J T H) v cov zero hg i.val i.isLt
  have hq : comb3 (auxBox s J T H d i) (v.2 i)=0 := by
    simpa only [qq,quotient,dite_eq_left i.isLt,LinearMap.comp_apply,LinearMap.proj_apply,LinearMap.snd_apply] using hz
  have eq := congrArg (extr3 (auxBox s J T H d i)) hq
  rw [extr3_comb3,map_zero] at eq
  exact congrFun eq c

end ProximityPrize.SubmissionBinaryLower.B6402ExceptionalInterpolation

end Merged_ExceptionalInterpolation

-- merged module LocalSupport
section Merged_LocalSupport
set_option Elab.async false

/-! Rectangular support of each shifted invariant basis element. A positive
spatial slice t^j allows at most two additional powers of the slope per t. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402LocalSupport
open Polynomial P64Found B6401ContactKerD B6401QuotInterp B6402SeedCoordinates B6402PrimarySystem
open B6402ExceptionalSystem B6402ExceptionalSupport B6402ExceptionalInterpolation
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
variable {K : Type*} [Field K]
noncomputable local instance : CommRing (Polynomial K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial K)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Fibre K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing ((Fibre K)[X]) := AddMonoidAlgebra.commRing

private theorem boxed_sum {α : Type*} (B : Finset α) {r w z : ℕ} (p : α → Fibre K)
    (h : ∀ i∈B, Bounds (p i) r w z) : Bounds (∑ i ∈ B,p i) r w z := by
  apply (in_box _ _ _ _).mp
  intro a b l ho
  rw [c3_sum]
  exact Finset.sum_eq_zero (fun i hi => (in_box _ _ _ _).mpr (h i hi) a b l ho)

def Series (p : (Fibre K)[X]) (r w z : ℕ) : Prop :=
    ∀ j, Bounds (p.coeff j) (r+2*j) w z

private theorem point {r w z : ℕ} {p : Fibre K}
    (h : ∀ a b l, c3 p a b l≠0 → a≤ r ∧ b≤ w ∧ l≤ z) : Bounds p r w z :=
  ⟨fun a b l hn => by simpa using (h a b l hn).1,
   fun a b l hn => by simpa using (h a b l hn).2.1,
   fun a b l hn => by simpa using (h a b l hn).2.2⟩

theorem term (t w r : ℕ) (p : K[X]) (r0 : ℕ) (hr : r≤ r0+2*t) :
    Series (monomial t (monomial w (monomial r p))) r0 w p.natDegree := by
  intro j; apply point
  intro a b l h
  by_cases ht : t=j <;> by_cases hw : w=b <;> by_cases hR : r=a <;>
    simp [c3,coeff_monomial,Finsupp.single_apply,ht,hw,hR] at h
  exact ⟨by omega,by omega,le_natDegree_of_ne_zero h⟩

theorem Series.mono {p : (Fibre K)[X]} {r w z r' w' z' : ℕ} (h : Series p r w z)
    (hr : r≤ r') (hw : w≤ w') (hz : z≤ z') : Series p r' w' z' :=
  fun j => (h j).mono (by omega) hw hz

theorem Series.add {p h : (Fibre K)[X]} {r w z : ℕ} (hp : Series p r w z) (hh : Series h r w z) :
    Series (p+h) r w z := by
  intro j; rw [coeff_add]; apply (in_box _ _ _ _).mp
  intro a b l ho
  rw [c3_add,(in_box _ _ _ _).mpr (hp j) a b l ho,(in_box _ _ _ _).mpr (hh j) a b l ho,add_zero]

theorem Series.mul {p h : (Fibre K)[X]} {r w z r' w' z' : ℕ} (hp : Series p r w z) (hh : Series h r' w' z') :
    Series (p*h) (r+r') (w+w') (z+z') := by
  intro j; rw [coeff_mul]; apply boxed_sum
  intro u hu
  have eq := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
  exact ((hp u.1).mul (hh u.2)).mono (by omega) le_rfl le_rfl

theorem const (p : K[X]) : Series (locC p) 0 0 p.natDegree := by
  simpa only [locC,monomial_zero_left] using term 0 0 0 p 0 (by omega)

theorem Series.pow {p : (Fibre K)[X]} {r w z : ℕ} (hp : Series p r w z) (i : ℕ) :
    Series (p^i) (i*r) (i*w) (i*z) := by
  induction i with
  | zero => simpa [locC] using const (1 : K[X])
  | succ i ih => simpa only [pow_succ,Nat.succ_mul] using ih.mul hp

theorem linearSlope : Series (locR : LocalPoly (Polynomial K)) 1 0 0 := by
  simpa [locR,monomial_zero_left,monomial_one_one_eq_X] using term 0 0 1 (1:K[X]) 1 (by decide)

theorem ordinate : Series (locW : LocalPoly (Polynomial K)) 0 1 0 := by
  simpa [locW,monomial_zero_left,monomial_one_one_eq_X] using term 0 1 0 (1:K[X]) 0 (by decide)

theorem spatial : Series (locT : LocalPoly (Polynomial K)) 0 0 0 := by
  simpa [locT,monomial_zero_left,monomial_one_one_eq_X] using term 1 0 0 (1:K[X]) 0 (by decide)

theorem invariant_pair : Series (localU : LocalPoly (Polynomial K)) 0 2 0 := by
  unfold localU
  apply Series.add (by simpa using (ordinate (K:=K)).pow 2)
  have ht := term 1 0 2 (1:K[X]) 0 (by decide)
  convert ht.mono le_rfl (by decide : 0≤2) (by simp) using 1
  simp only [locR,locT,←C_mul_X_pow_eq_monomial,map_one,one_mul,pow_zero,pow_one,mul_one,map_pow]
  exact mul_comm _ _

theorem basis (x : K) (y : K[X]) (q : ℕ) (hy : y.natDegree≤ q) (k r b a : ℕ) :
    Series (kerDLocalPoly (C x) y (k,r,b,a)) (k+r) (2*b+r) (q*(2*b+r)) := by
  have x0 : Series (locC (C x)) 0 0 0 := by simpa using const (C x)
  have x2 : Series (locC ((C x)^2)) 0 0 0 := by simpa [←map_pow] using const (C (x^2))
  have y2 : (y^2).natDegree≤2*q := natDegree_pow_le.trans (Nat.mul_le_mul_left 2 hy)
  have sy : Series (locC y + locC (C x)*locR + locW) 1 1 q :=
    (((const y).mono (by decide) (by decide) hy).add ((x0.mul linearSlope).mono (by decide) (by decide) (by omega))).add
      (ordinate.mono (by decide) le_rfl (by omega))
  have sb : Series (locC (y^2)+localU) 0 2 (2*q) :=
    ((const _).mono le_rfl (by decide) y2).add (invariant_pair.mono le_rfl le_rfl (by omega))
  have base := ((((linearSlope (K:=K)).pow k).mul (sy.pow r)).mul ((x2.add spatial).pow a)).mul (sb.pow b)
  unfold kerDLocalPoly
  convert base using 1 <;> simp <;> ring

theorem sum (x : K) (y : K[X]) (q : ℕ) (hy : y.natDegree≤ q) {w W s J T : ℕ} (hw : 0< w)
    (fc : KerDIdx w W s → K[X])
    (weight : ∀ e, fc e≠0 → (fc e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)≤ T)
    (ordinate_cap : ∀ e, fc e≠0 → 2*e.1.2.2.1+e.1.2.1≤ J) :
    Series (localized x y fc) s J T := by
  intro i
  unfold localized
  rw [finsetSum_coeff]
  apply boxed_sum
  intro e _
  by_cases hz : fc e=0
  · rw [hz]; simp only [locC,map_zero,zero_mul,coeff_zero]
    exact point (fun a b l hn => False.elim (hn (c3_zero a b l)))
  rcases e with ⟨⟨k,r,b,a⟩,he⟩
  have hcap := ((mem_kerDIdxFinset_iff w W s hw k r b a).mp he).2.1
  exact (((const _).mul (basis x y q hy k r b a) i).mono (by omega) (by simpa using ordinate_cap _ hz) (weight _ hz))

end ProximityPrize.SubmissionBinaryLower.B6402LocalSupport

end Merged_LocalSupport
end UnitOfLocalSupport

-- Source unit Moments.lean
section UnitOfMoments
set_option Elab.async false

-- merged module CombinedInterpolation
section Merged_CombinedInterpolation
set_option Elab.async false

/-! Interpolate over the original seed field. A surplus counts all primary
coefficients, extra missed-fibre rows and their auxiliary columns together. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402CombinedInterpolation
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402SeedCoordinates B6402QuotientSpace B6402PrimarySystem B6402QuotientDimension
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {K ι β ε : Type*} [Field K] [CharP K 2] [Fintype ι] [Fintype β] [Fintype ε]
variable {w W WF s d q T H : ℕ}

theorem interpolate (hw : 0< w) (hd : d≤ s) (hH : H≤ T)
    (m k : ι → ℕ) (x : ι → K) (y : ι → K[X]) (hy : ∀ i, (y i).natDegree≤ q)
    (fc : KerDIdx w WF d → K[X]) (F : ContactPoly (Polynomial K))
    (hF : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : B6402MixedDegree.mixed q F≤ H)
    (hirr : Irreducible F) (hR : 0< F.natDegree) (dF : contactDeriv F=0)
    (hirrK : Irreducible (liftCRat F))
    (ord : ∀ i, twOrdGE (localized (x i) (y i) fc) (k i))
    (exactOrd : ∀ i, ∃ a b, a+b=k i ∧ twCoeff (localized (x i) (y i) fc) a b ≠ 0)
    (extra : ((Global K w W s q T × Aux K m k s d q T H) × (β → K)) →ₗ[K] (ε → K))
    (extra_unique : ∀ z, extra ((0,0),z)=0 → z=0)
    (surplus : (∑ i, Fintype.card (Seeds (m i) s q T)) + Fintype.card ε +
        Fintype.card (Slots w (W-wdeg w F) (s-F.natDegree) q (T-B6402MixedDegree.mixed q F)) <
        Fintype.card (Slots w W s q T) +
        (∑ i, Fintype.card (Seeds (m i-k i) (s-d) q (T-H))) + Fintype.card β) :
    ∃ (u : Global K w W s q T) (v : Aux K m k s d q T H) (z : β → K),
      extra ((u,v),z)=0 ∧ resultant F (source q T u) F.natDegree s≠0 ∧
      (∀ i, twOrdGE (localized (x i) (y i) (decode (width q T) u) -
         localized (x i) (y i) fc*multiplier (decode (localWidth q (T-H)) (v i))) (m i)) ∧
      contactDeriv (source q T u)=0 ∧ (source q T u).natDegree≤ s ∧
        wdeg w (source q T u)≤ W ∧ B6402MixedDegree.mixed q (source q T u)≤ T := by
  classical
  let rows := ((primary m k x y fc).comp (LinearMap.fst K _ (β → K))).prod extra
  let out := (LinearMap.fst K (Global K w W s q T) (Aux K m k s d q T H)).comp (LinearMap.fst K _ (β → K))
  have hfc := hF ▸ height
  have unique : ∀ a, rows a=0 → out a=0 → a=0 := by
    rintro ⟨⟨u,v⟩,z⟩ hz hu
    have hp : primary m k x y fc (u,v)=0 := congrArg Prod.fst hz
    have he : extra ((u,v),z)=0 := congrArg Prod.snd hz
    change u=0 at hu
    have hv : v=0 := zero_aux m k x y fc hw hd hH hy hfc ord exactOrd (u,v) hp hu
    subst u; subst v
    have hh := extra_unique z he
    subst z; rfl
  have hdim : Module.finrank K (Rows K m s q T × (ε → K)) +
      Module.finrank K (Global K w (W-wdeg w F) (s-F.natDegree) q (T-B6402MixedDegree.mixed q F)) <
      Module.finrank K ((Global K w W s q T × Aux K m k s d q T H) × (β → K)) := by
    simpa only [Rows,Global,Aux,Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype] using surplus
  obtain ⟨⟨⟨u,v⟩,z⟩,hz,hout⟩ := exists_outside_multiples rows out (multiples F w W s q T) unique hdim
  have hp : primary m k x y fc (u,v)=0 := congrArg Prod.fst hz
  exact ⟨u,v,z,congrArg Prod.snd hz,proper_resultant F w W s q T hw hirr hR dF hirrK u hout,
    kernel_contact m k x y fc hw hd hH hy hfc (u,v) hp,source_bounds hw u⟩

end ProximityPrize.SubmissionBinaryLower.B6402CombinedInterpolation

end Merged_CombinedInterpolation

-- merged module Moments
section Merged_Moments
set_option Elab.async false

/-! The exact dimension of a graded seed-coordinate space, with explicit
conditions excluding natural-subtraction truncation. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402Moments
open B6401ContactKerD B6401QuotInterp B6402SeedCoordinates B6402QuotientSpace
open B6402PrimarySystem B6402FilteredJets
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000

theorem widths {α : Type*} [Fintype α] (v : α → ℕ) (q T : ℕ)
    (cap : ∀ a,q*v a≤ T+1) :
    Fintype.card (Indices (fun a => T+1-q*v a)) + q*(∑ a,v a) =
      Fintype.card α*(T+1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Finset.mul_sum,←Finset.sum_add_distrib]
  calc _ = ∑ _ : α, (T+1) :=
          Finset.sum_congr rfl (fun i _ => Nat.sub_add_cancel (cap i))
       _ = _ := by simp

def globalSlope (w W s : ℕ) :=
  ∑ k ∈ Finset.range (s+1), ∑ r ∈ Finset.range 2,
    if k+r≤ s ∧ k*(w-1)+r*w≤ W then
      let rem := W-(k*(w-1)+r*w)
      let n := rem/(2*w)
      k*((n+1)*(rem/2+1)-w*n*(n+1)/2)
    else 0

/-- Group the slope exponent by its outer parity block as in PR 694. -/
theorem slope_sum (wY W s : ℕ) (hwY : 0< wY) :
    (∑ e ∈ kerDIdxFinset wY W s,e.1) = globalSlope wY W s := by
  unfold kerDIdxFinset globalSlope
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl; intro r _
      by_cases hkr : k + r ≤ s
      · simp only [hkr, ↓reduceIte, true_and]
        by_cases hcost : k * (wY - 1) + r * wY ≤ W
        · simp only [hcost, ↓reduceIte]
          rw [Finset.sum_biUnion]
          · trans ∑ b ∈ Finset.range ((W - (k * (wY - 1) + r * wY)) / (2 * wY) + 1),
                k * ((W - (k * (wY - 1) + r * wY) - 2 * b * wY) / 2 + 1)
            · apply Finset.sum_congr rfl; intro b _
              rw [Finset.sum_image]
              · simp [Finset.sum_const, smul_eq_mul, mul_comm]
              · intro a1 _ a2 _ h; exact (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2
            · rw [←Finset.mul_sum, sum_parity_block_eq wY (W-(k*(wY-1)+r*wY)) hwY]
          · intro b1 _ b2 _ hne
            dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
            simp only [Finset.mem_image] at hx1 hx2
            rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h⟩
            exact hne (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).1.symm
        · simp [hcost]
      · simp [hkr]
    · intro r1 _ r2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
      split_ifs at hx1 <;> [skip; simp at hx1; simp at hx1]
      split_ifs at hx2 <;> [skip; simp at hx2; simp at hx2]
      simp only [Finset.mem_biUnion, Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨_, _, _, _, rfl⟩; rcases hx2 with ⟨_, _, _, _, h⟩
      exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
  · intro k1 _ k2 _ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_biUnion] at hx1 hx2
    rcases hx1 with ⟨r1, _, hx1⟩; rcases hx2 with ⟨r2, _, hx2⟩
    split_ifs at hx1 <;> [skip; simp at hx1; simp at hx1]
    split_ifs at hx2 <;> [skip; simp at hx2; simp at hx2]
    simp only [Finset.mem_biUnion, Finset.mem_image] at hx1 hx2
    rcases hx1 with ⟨_, _, _, _, rfl⟩; rcases hx2 with ⟨_, _, _, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

theorem global_moment (w W s : ℕ) (hw : 0< w) :
    (∑ e : KerDIdx w W s,grade e.1)=yWeightSumClosed w W s+globalSlope w W s := by
  rw [Finset.sum_coe_sort]
  simp only [grade,Finset.sum_add_distrib]
  rw [←yWeightSum_eq_closed w W s hw,←slope_sum w W s hw]
  simp only [yWeightSum,Finset.sum_add_distrib]

theorem global_grade_le (w W s : ℕ) (hw : 1< w) (e : KerDIdx w W s) :
    grade e.1 ≤ W/(w-1) := by
  rcases e with ⟨⟨k,r,b,a⟩,he⟩
  have bound := ((mem_kerDIdxFinset_iff w W s (by omega) k r b a).mp he).2.2
  apply (Nat.le_div_iff_mul_le (by omega : 0< w-1)).mpr
  change (2*b+r+k)*(w-1)≤ W
  have h := Nat.mul_le_mul_left (2*b+r) (Nat.sub_le w 1)
  nlinarith only [h,bound]

theorem local_grade_le (m s : ℕ) (e : LocalBasisIdx m s) : localWeight e.1 ≤ s+2*m := by
  rcases e with ⟨⟨u,j,a,b⟩,he⟩
  have h := (mem_localBasisFinset_iff m s u j a b).mp he
  change u+j+2*b≤ s+2*m; omega

theorem global_dim (w W s q T : ℕ) (hw : 1< w) (hcap : q*(W/(w-1))≤ T+1) :
    Fintype.card (Slots w W s q T) + q*(∑ e : KerDIdx w W s,grade e.1) =
      varsKerDExact w W s*(T+1) := by
  have h := widths (fun e : KerDIdx w W s => grade e.1) q T
    (fun e => (Nat.mul_le_mul_left q (global_grade_le w W s hw e)).trans hcap)
  rwa [card_kerDIdx _ _ _ (by omega)] at h

theorem local_dim (m s q T : ℕ) (hc : q*(s+2*m)≤ T+1) :
    Fintype.card (Seeds m s q T) + q*(∑ e : LocalBasisIdx m s,localWeight e.1) = rankKerD m s*(T+1) := by
  have h := widths (fun e : LocalBasisIdx m s => localWeight e.1) q T
    (fun e => (Nat.mul_le_mul_left q (local_grade_le m s e)).trans hc)
  rwa [card_localBasisIdx] at h

end ProximityPrize.SubmissionBinaryLower.B6402Moments

end Merged_Moments
end UnitOfMoments

-- Source unit ExceptionalQuartic.lean
section UnitOfExceptionalQuartic
set_option Elab.async false

-- merged module LocalInput
section Merged_LocalInput
set_option Elab.async false

/-! The source-degree hypotheses of the exceptional row recursion hold for
the original mixed-degree basis at every site. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402LocalInput
open Polynomial B6401ContactKerD B6401QuotInterp B6402MixedDegree B6402SeedCoordinates B6402QuotientSpace
open B6402PrimarySystem B6402ExceptionalSystem B6402ExceptionalSupport B6402ExceptionalInterpolation B6402LocalSupport
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {K : Type*} [Field K] [CharP K 2]

theorem shifted_source {w W s q T : ℕ} (hw : 1< w) (x : K) (y : K[X]) (hy : y.natDegree≤ q)
    (u : Global K w W s q T) (j : ℕ) :
    Bounds ((localSource x y u).coeff j) (s+3*j) (W/(w-1)) T := by
  have h := B6402LocalSupport.sum (J:=W/(w-1)) (T:=T) x y q hy (by omega : 0< w) (decode (width q T) u)
  have wt (e : KerDIdx w W s) (hn : decode (width q T) u e≠0) :
      (decode (width q T) u e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)≤ T := by
    have hg := decode_with_grade (fun e : KerDIdx w W s => q*grade e.1) T u e hn
    change (decode (width q T) u e).natDegree+q*grade e.1≤ T at hg
    have he : 2*e.1.2.2.1+e.1.2.1≤ grade e.1 := by unfold grade; omega
    have := Nat.mul_le_mul_left q he; omega
  have wy (e : KerDIdx w W s) (_ : decode (width q T) u e≠0) : 2*e.1.2.2.1+e.1.2.1≤ W/(w-1) := by
    have hh := B6402Moments.global_grade_le w W s hw e
    unfold grade at hh; omega
  exact (h wt wy j).mono (by omega) le_rfl le_rfl

theorem factor_series {w WF q H : ℕ} (hw : 0< w) (x : K) (y : K[X]) (hy : y.natDegree≤ q)
    (fc : KerDIdx w WF 1 → K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (ordeg : ∀ i, (F.coeff i).natDegree≤5) :
    Series (localized x y fc) 1 5 H := by
  have h := B6402LocalSupport.sum (J:=5) (T:=H) x y q hy hw fc
  have wt (e : KerDIdx w WF 1) (hn : fc e≠0) : (fc e).natDegree+q*(2*e.1.2.2.1+e.1.2.1)≤ H := by
    have hi := coordinate_bound hw fc (heq ▸ height) e hn
    have le := Nat.mul_le_mul_left q (Nat.le_add_right (2*e.1.2.2.1+e.1.2.1) e.1.1)
    omega
  have wy (e : KerDIdx w WF 1) (hn : fc e≠0) : 2*e.1.2.2.1+e.1.2.1≤5 := by
    have hc : coord F e=fc e := heq ▸ coord_sum hw fc e
    have hc' : coord F e≠0 := hc ▸ hn
    have h1 : (F.coeff e.1.1).coeff (2*e.1.2.2.1+e.1.2.1)≠0 := by
      intro hz; apply hc'; simp [coord,hz]
    exact (le_natDegree_of_ne_zero h1).trans (ordeg _)
  exact h wt wy

theorem shifted_factor {w WF q H : ℕ} (hw : 0< w) (x : K) (y : K[X]) (hy : y.natDegree≤ q)
    (fc : KerDIdx w WF 1 → K[X]) (F : ContactPoly (Polynomial K))
    (heq : F=∑ e,cC (fc e)*kerDBasisPoly e.1) (height : mixed q F≤ H)
    (ordeg : ∀ i, (F.coeff i).natDegree≤5) (j : ℕ) :
    Bounds ((localized x y fc).coeff (j+1)) (3*(j+1)) 5 H := by
  exact (factor_series hw x y hy fc F heq height ordeg (j+1)).mono (by omega) le_rfl le_rfl


end ProximityPrize.SubmissionBinaryLower.B6402LocalInput

end Merged_LocalInput

-- merged module ExceptionalQuartic
section Merged_ExceptionalQuartic
set_option Elab.async false

/-! On every exceptional fibre use the same w³ and two-degree quotient
allowance. The local recursion only requires a nonzero remaining factor. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402ExceptionalQuartic
open Polynomial P64Found B6402ExceptionalSystem B6402ExceptionalSupport B6402LocalSupport
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {K : Type*} [Field K]
noncomputable local instance : CommRing (Polynomial K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial K)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Fibre K) := AddMonoidAlgebra.commRing

theorem ordinate_cube : Bounds ((Polynomial.X : Fibre K)^3) 0 5 0 := by
  have h := ((ordinate (K:=K)).pow 3) 0
  change Bounds (((Polynomial.C (Polynomial.X : Fibre K))^3).coeff 0) _ _ _ at h
  rw [←map_pow,coeff_C_zero] at h
  exact h.mono (by decide) (by decide) (by decide)

noncomputable def tail (p : Fibre K) := p.divX.divX.divX

theorem factor (p : Fibre K) (H : ℕ) (hn : p≠0) (support : Bounds p 0 5 H)
    (low : ∀ j<3,p.coeff j=0) :
    p=(Polynomial.X : Fibre K)^3 * tail p ∧ tail p≠0 ∧ Bounds (tail p) 0 2 H := by
  have ident : p=(Polynomial.X : Fibre K)^3*tail p := by
    apply Polynomial.ext
    intro j
    rw [coeff_X_pow_mul']
    by_cases hj : 3≤ j
    · rw [if_pos hj]
      simp only [tail,coeff_divX]
      congr 1; omega
    · rw [if_neg hj]
      exact low _ (by omega)
  refine ⟨ident,fun hp => hn (by rw [ident,hp,mul_zero]),?_⟩
  apply (in_box _ _ _ _).mp
  intro a b l outside
  by_contra hz
  have hc : c3 p a (b+3) l≠0 := by
    simpa only [tail,c3,coeff_divX,Nat.add_assoc] using hz
  have hr := support.slope a (b+3) l hc
  have hw := support.ordinate a (b+3) l hc
  have ht := support.seed a (b+3) l hc
  simp at hr hw ht
  exact outside (by simp [box]; omega)

end ProximityPrize.SubmissionBinaryLower.B6402ExceptionalQuartic

end Merged_ExceptionalQuartic
end UnitOfExceptionalQuartic

-- Source unit MissedFibres.lean
section UnitOfMissedFibres
set_option Elab.async false

/-! The regular-fibre parity used by the 6402 extra interpolation conditions.
All derivatives are ordinary formal derivatives in characteristic two. -/

namespace ProximityPrize.SubmissionBinaryLower.B6402MissedFibres

open Polynomial B6401ContactKerD B6401ResLineOrd
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {K : Type*}
local notation "B" => BiPoly K

section Parity
variable [CommRing K] [IsDomain K]

noncomputable def flow (f₀ f₁ v : B) : B := f₁*dXBi v + f₀*v.derivative

private lemma flow_add (a b p q : B) :
    flow a b (p+q) = flow a b p + flow a b q := by
  simp only [flow, dXBi_add, derivative_add]; ring

private lemma flow_mul (a b p q : B) :
    flow a b (p*q) = flow a b p*q+p*flow a b q := by
  simp only [flow, dXBi_mul, derivative_mul]; ring

private lemma flow_one (a b : B) : flow a b 1 = 0 := by
  have h : dXBi (1:B) = 0 := by ext j; simp [coeff_dXBi,coeff_one]; split_ifs <;> simp
  simp [flow,h]

private lemma flow_eigen_pow (a b v h : B) (hv : flow a b v = h*v) (n : ℕ) :
    flow a b (v^n) = (n:B)*h*v^n := by
  induction n with
  | zero => simp [flow_one]
  | succ n ih => rw [pow_succ,flow_mul,ih,hv,Nat.cast_succ]; ring

private lemma flow_sum (a b : B) (v : ℕ → B) (n : ℕ) :
    flow a b (∑ j ∈ Finset.range n, v j) = ∑ j ∈ Finset.range n, flow a b (v j) := by
  induction n with
  | zero =>
    have h : dXBi (0:B) = 0 := by ext j; simp [coeff_dXBi]
    simp [flow,h]
  | succ n ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,flow_add,ih]

private lemma shifted_sum (a b : ℕ → B) (n : ℕ) (h₀ : a 0=0) (hn : b n=0)
    (h : ∀ j< n, a (j+1) = -b j) :
    (∑ j ∈ Finset.range (n+1), (a j+b j)) = 0 := by
  rw [Finset.sum_add_distrib,Finset.sum_range_succ' a,Finset.sum_range_succ b,h₀,hn,add_zero,add_zero]
  rw [Finset.sum_congr rfl (fun j hj => h j (Finset.mem_range.mp hj)), Finset.sum_neg_distrib,neg_add_cancel]

variable [CharP K 2]

/-- The slope resultant is an eigenvector of the vector field defined by F,
including when the resultant is identically zero. -/
theorem resultant_flow (F G : ContactPoly K) (s : ℕ) (hF : F.natDegree≤1)
    (hG : G.natDegree≤ s) (dF : contactDeriv F=0) (dG : contactDeriv G=0) :
    flow (F.coeff 0) (F.coeff 1) (resultant F G 1 s) =
      (s:B)*dXBi (F.coeff 1)*resultant F G 1 s := by
  classical
  let a := F.coeff 0
  let b := F.coeff 1
  let h := dXBi b
  have haX : dXBi a=0 := by
    simpa [a,coeff_contactDeriv] using congrArg (fun p : ContactPoly K => p.coeff 0) dF
  have haY : a.derivative=h := by
    have hx : h + a.derivative = 0 := by
      simpa [h,b,a,coeff_contactDeriv] using congrArg (fun p : ContactPoly K => p.coeff 1) dF
    have htwo : (2:B)=0 := CharP.cast_eq_zero _ 2
    linear_combination hx - h * htwo
  have bY : b.derivative=0 := by
    have hh := congrArg (fun p : ContactPoly K => p.coeff 2) dF
    have h2 := coeff_eq_zero_of_natDegree_lt (show F.natDegree<2 by omega)
    have hz : dXBi (0:B)=0 := by ext j; simp [coeff_dXBi]
    simpa [b,coeff_contactDeriv,h2,hz] using hh
  have ha : flow a b a=h*a := by simp [flow,haX,haY]; ring
  have hb : flow a b b=h*b := by simp [flow,bY,h]; ring
  let p (j : ℕ) := b*dXBi (G.coeff j)*a^j*b^(s-j)
  let t (j : ℕ) := a*(G.coeff j).derivative*a^j*b^(s-j)
  have gX₀ : dXBi (G.coeff 0)=0 := by
    simpa [coeff_contactDeriv] using congrArg (fun v : ContactPoly K => v.coeff 0) dG
  have gYs : (G.coeff s).derivative=0 := by
    have hh:=congrArg (fun v : ContactPoly K => v.coeff (s+1)) dG
    have hh' := coeff_eq_zero_of_natDegree_lt (show G.natDegree< s+1 by omega)
    have hz : dXBi (0:B)=0 := by ext j; simp [coeff_dXBi]
    simpa [coeff_contactDeriv,hh',hz] using hh
  have cancel : (∑ j ∈ Finset.range (s+1), (p j+t j))=0 := by
    apply shifted_sum _ _ _ (by simp [p,gX₀]) (by simp [t,gYs])
    intro j hj
    have hh : dXBi (G.coeff (j+1)) + (G.coeff j).derivative = 0 := by
      simpa [coeff_contactDeriv] using congrArg (fun v : ContactPoly K => v.coeff (j+1)) dG
    have hh' : dXBi (G.coeff (j+1)) = -(G.coeff j).derivative := eq_neg_of_add_eq_zero_left hh
    dsimp [p,t]
    rw [hh',show s-j=(s-(j+1))+1 by omega,pow_succ,pow_succ]; ring
  rw [resultant_deg1_char2]
  change flow a b (∑ j ∈ Finset.range (s+1), G.coeff j*a^j*b^(s-j)) =
    (s:B)*h*∑ j ∈ Finset.range (s+1), G.coeff j*a^j*b^(s-j)
  rw [flow_sum,Finset.mul_sum]
  have hEach (j : ℕ) (hj : j∈Finset.range (s+1)) :
      flow a b (G.coeff j*a^j*b^(s-j)) =
        (p j+t j) + (s:B)*h*(G.coeff j*a^j*b^(s-j)) := by
    have hj' : j≤ s := by simpa using hj
    rw [flow_mul,flow_mul,flow_eigen_pow _ _ _ _ ha,flow_eigen_pow _ _ _ _ hb]
    have hadd : ((s-j : ℕ):B)+(j:B)=(s:B) := by
      simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n:B)) (Nat.sub_add_cancel hj')
    dsimp [p,t,flow]
    linear_combination h * G.coeff j * a^j * b^(s-j) * hadd
  rw [Finset.sum_congr rfl hEach,Finset.sum_add_distrib,cancel,zero_add]

/-- Once an odd number of spatial layers vanishes, the next layer is automatic
at any prime transverse to this vector field. -/
theorem next_layer {a b π φ eigen : B} (hπ : Prime π) (hregular : ¬ π ∣ flow a b π)
    (hφ : flow a b φ=eigen*φ) (j : ℕ) (hd : π^(2*j+1) ∣ φ) :
    π^(2*j+2) ∣ φ := by
  obtain ⟨u,hu⟩ := hd
  have htwo : (2:B)=0 := CharP.cast_eq_zero _ 2
  have hs : flow a b (π^(2*j))=0 := by
    rw [show 2*j=j+j by omega,pow_add,flow_mul]
    linear_combination flow a b (π^j) * π^j * htwo
  rw [hu,pow_succ,flow_mul,flow_mul,hs,zero_mul,zero_add] at hφ
  have cancel : flow a b π*u = π*(eigen*u - flow a b u) := by
    apply mul_left_cancel₀ (pow_ne_zero (2*j) hπ.ne_zero)
    linear_combination hφ
  have hd' : π ∣ flow a b π*u := ⟨_,cancel⟩
  obtain ⟨v,hv⟩ := (hπ.dvd_or_dvd hd').resolve_left hregular
  refine ⟨v,?_⟩
  rw [hu,hv,show 2*j+2=(2*j+1)+1 by omega,pow_succ]; ring

/-- The actual spatial fibre in the promoted polynomial representation. -/
theorem regular_fibre_next (F G : ContactPoly K) (x : K) (s j : ℕ)
    (hF : F.natDegree≤1) (hG : G.natDegree≤ s)
    (dF : contactDeriv F=0) (dG : contactDeriv G=0)
    (hreg : ¬ C ((Polynomial.X : Polynomial K)-C x) ∣ F.coeff 1)
    (hd : C ((Polynomial.X : Polynomial K)-C x)^(2*j+1) ∣ resultant F G 1 s) :
    C ((Polynomial.X : Polynomial K)-C x)^(2*j+2) ∣ resultant F G 1 s := by
  have hp : Prime (C ((Polynomial.X : Polynomial K)-C x) : B) := Polynomial.prime_C_iff.mpr (Polynomial.prime_X_sub_C x)
  have hdx : dXBi (C ((Polynomial.X : Polynomial K)-C x) : B)=1 := by
    apply Polynomial.ext
    intro k
    by_cases hk : k=0
    · subst k; simp [coeff_dXBi]
    · simp [coeff_dXBi,coeff_C,coeff_one,hk]
  apply next_layer hp (a:=F.coeff 0) (b:=F.coeff 1) _ (resultant_flow F G s hF hG dF dG) j hd
  simpa only [flow,hdx,derivative_C,mul_one,mul_zero,add_zero] using hreg

end Parity

section WitnessRoots
variable [Field K]

/-- A polynomial with these fit and miss orders has too many roots for its
spatial cap. This applies unchanged to the originally chosen agreement set. -/
theorem zero_of_fit_and_miss {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι ↪ K)
    (fits marked : Finset ι) (P : Polynomial K) (m b : ℕ) (hb : b ≤ m)
    (hfit : ∀ i ∈ fits, (Polynomial.X-C (x i))^(2*(if i∈marked then m else m-b)) ∣ P)
    (hmiss : ∀ i ∈ marked, i∉fits → (Polynomial.X-C (x i))^(2*b) ∣ P)
    (hdeg : P.natDegree < 2*((m-b)*fits.card+b*marked.card)) : P=0 := by
  classical
  let n (i : ι) := (if i ∈ fits then 2*(m-b) else 0) + (if i ∈ marked then 2*b else 0)
  have hit (i : ι) : (Polynomial.X-C (x i))^(n i) ∣ P := by
    by_cases f : i ∈ fits
    · have hi := hfit i f
      by_cases z : i ∈ marked
      · simpa [n,f,z,show 2*(m-b)+2*b=2*m by omega] using hi
      · simpa [n,f,z] using hi
    · by_cases z : i ∈ marked
      · simpa [n,f,z] using hmiss i z f
      · simp [n,f,z]
  have hd : (∏ i : ι, (Polynomial.X-C (x i))^(n i)) ∣ P := by
    apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij
      apply IsCoprime.pow
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr (fun he => hij (x.injective he))))
    · exact fun i _ => hit i
  by_contra hP
  have hw := natDegree_le_of_dvd hd hP
  rw [natDegree_prod _ _ (fun i _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at hw
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one] at hw
  have hsum : (∑ i : ι, n i)=fits.card*(2*(m-b))+marked.card*(2*b) := by
    simp [n,Finset.sum_add_distrib]
  rw [hsum] at hw
  nlinarith only [hw,hdeg]

end WitnessRoots

section RegularFibres
variable [CommRing K] [IsDomain K] [CharP K 2]

/-- An upper bound on the ordinate degree that does not use the number of
seed monomials or the spatial size of the coefficient field. -/
theorem resultant_ordinate_degree (F G : ContactPoly K) (s J : ℕ)
    (ha : (F.coeff 0).natDegree ≤ 5) (hb : (F.coeff 1).natDegree ≤ 4)
    (hg : ∀ j≤ s, G.coeff j ≠ 0 → (G.coeff j).natDegree+j ≤ J) :
    (resultant F G 1 s).natDegree ≤ J+4*s := by
  rw [resultant_deg1_char2]
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun j hj => ?_)
  dsimp only [Function.comp_apply]
  by_cases h0 : G.coeff j=0
  · simp [h0]
  · have hj' : j≤ s := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hj
    have hg' := hg j hj' h0
    have hp : (F.coeff 0^j).natDegree ≤ j*5 := natDegree_pow_le.trans (Nat.mul_le_mul_left j ha)
    have hq : (F.coeff 1^(s-j)).natDegree ≤ (s-j)*4 := natDegree_pow_le.trans (Nat.mul_le_mul_left _ hb)
    have hm := natDegree_mul_le (p:=G.coeff j) (q:=F.coeff 0^j)
    exact natDegree_mul_le.trans (by omega)


end RegularFibres

section WitnessEvaluation
variable [Field K] [CharP K 2]

omit [CharP K 2] in
private lemma evaluated_sum (G : ContactPoly K) (P : Polynomial K) (s : ℕ) (hs : G.natDegree≤ s) :
    B6401QuotInterp.evalContact G P =
      ∑ j ∈ Finset.range (s+1), (G.coeff j).eval P * P.derivative^j := by
  unfold B6401QuotInterp.evalContact
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_eq_sum_range' (evalRingHom P) (Nat.lt_succ_of_le hs) P.derivative

/-- The resultant evaluated on the original witness equals the auxiliary
equation on its derivative graph, times the s-th power of the slope coefficient. -/
theorem resultant_on_witness (F G : ContactPoly K) (P : Polynomial K) (s : ℕ)
    (hF : F.natDegree≤1) (hG : G.natDegree≤ s)
    (onF : B6401QuotInterp.evalContact F P=0) :
    (resultant F G 1 s).eval P =
      ((F.coeff 1).eval P)^s * B6401QuotInterp.evalContact G P := by
  rw [evaluated_sum F P 1 hF] at onF
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,zero_add,pow_zero,mul_one,pow_one] at onF
  have h0 : (F.coeff 0).eval P = (F.coeff 1).eval P*P.derivative := by
    have htwo : (2 : Polynomial K)=0 := CharP.cast_eq_zero _ 2
    linear_combination onF - ((F.coeff 1).eval P*P.derivative)*htwo
  rw [resultant_deg1_char2,evaluated_sum G P s hG,Finset.mul_sum]
  rw [←coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [map_mul, map_pow, coe_evalRingHom, h0, mul_pow]
  have h : ((F.coeff 1).eval P)^j * ((F.coeff 1).eval P)^(s-j) = ((F.coeff 1).eval P)^s := by
    rw [←pow_add]; congr 1; have := Finset.mem_range.mp hj; omega
  linear_combination (G.coeff j).eval P * P.derivative^j * h

theorem missed_roots_of_resultant (F G : ContactPoly K) (P : Polynomial K) (x : K) (s b : ℕ)
    (hF : F.natDegree≤1) (hG : G.natDegree≤ s) (onF : B6401QuotInterp.evalContact F P=0)
    (unit : IsCoprime ((Polynomial.X : Polynomial K)-C x) ((F.coeff 1).eval P))
    (hd : C ((Polynomial.X : Polynomial K)-C x)^(2*b) ∣ resultant F G 1 s) :
    ((Polynomial.X : Polynomial K)-C x)^(2*b) ∣ B6401QuotInterp.evalContact G P := by
  obtain ⟨Q,hQ⟩ := hd
  have h := congrArg (fun f : B => f.eval P) hQ
  simp only [eval_mul,eval_pow,eval_C,resultant_on_witness F G P s hF hG onF] at h
  have cop : IsCoprime (((Polynomial.X : Polynomial K)-C x)^(2*b)) (((F.coeff 1).eval P)^s) := unit.pow
  exact cop.dvd_of_dvd_mul_left ⟨_,h⟩

end WitnessEvaluation

end ProximityPrize.SubmissionBinaryLower.B6402MissedFibres
end UnitOfMissedFibres

-- Source unit RegularSystem.lean
section UnitOfRegularSystem
set_option Elab.async false

/-! The actual regular-fibre equations on the translated resultant. Their
output is indexed by the even spatial slices and bounded seed coefficients. -/
namespace ProximityPrize.SubmissionBinaryLower.B6402RegularSystem
open Polynomial B6401ContactKerD B6401QuotInterp B6401ResLineOrd
open B6402MixedDegree B6402SeedCoordinates B6402PrimarySystem B6402QuotientSpace
open P64Found P64LineOrder
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {K : Type*} [Field K] [CharP K 2]

private theorem slice_weight {F : ContactPoly (Polynomial K)} {q h : ℕ}
    (hf : mixed q F≤ h) (k : ℕ) : WtLE 0 q 1 h (F.coeff k) := by
  intro a b l hc
  let p := ((F.coeff k).coeff b).coeff a
  have hcoeff : p.coeff l ≠ 0 := hc
  have hp : p≠0 := fun e => hcoeff (by simp [e])
  have lo := le_natDegree_of_ne_zero hcoeff
  have hi := (mixed_le_iff q h F).mp hf k b a hp
  change p.natDegree + q*(b+k) ≤ _ at hi
  simp only [zero_mul,zero_add,one_mul]; rw [Nat.mul_add] at hi; omega

private theorem pow_weight {q h : ℕ} {p : BiPoly (Polynomial K)} (hp : WtLE 0 q 1 h p) (b : ℕ) :
    WtLE 0 q 1 (b*h) (p^b) := by
  induction b with
  | zero =>
    intro i j l hn
    by_cases hj : j=0 <;> by_cases hi : i=0 <;> by_cases hl : l=0 <;>
      simp_all [c3,coeff_one]
  | succ b ih =>
    simpa only [Nat.succ_mul,pow_succ] using ih.mul hp

noncomputable local instance : CommRing (Polynomial K) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial K)) := AddMonoidAlgebra.commRing
noncomputable local instance : CommRing (Polynomial (Polynomial (Polynomial K))) := AddMonoidAlgebra.commRing

theorem resultant_weight (F G : ContactPoly (Polynomial K)) (q H T s : ℕ)
    (hf : mixed q F ≤ H) (hg : mixed q G ≤ T) :
    WtLE (F:=K) 0 q 1 (T+s*H) (show BiPoly (Polynomial K) from Polynomial.resultant F G 1 s) := by
  rw [resultant_deg1_char2]
  intro a b l hn
  rw [c3_sum] at hn
  obtain ⟨j,hj,hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have hl := (slice_weight hg j).mul (pow_weight (slice_weight hf 0) j)
  have hb := (hl.mul (pow_weight (slice_weight hf 1) (s-j))) a b l hc
  have : j+(s-j)=s := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  rw [←this,Nat.add_mul]; omega

def start (m s i : ℕ) := 2*m+3*s-2*i
abbrev Slice (m s b J : ℕ) := Σ i : Fin b, Fin (J+4*s-start m s i+1)
abbrev Tests (m s b J cap : ℕ) := Slice m s b J × Fin (cap+1)

variable {w W s q T : ℕ}
noncomputable def phi (F : ContactPoly (Polynomial K)) (x : K) (y : K[X])
    (u : Global K w W s q T) : BiPoly (Polynomial K) :=
  lineShiftHom x y (resultant F (source q T u) 1 s)

theorem phi_add (F : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (u v : Global K w W s q T) :
    phi F x y (u+v)=phi F x y u+phi F x y v := by
  simp only [phi,source_add,resultant_deg1_char2,coeff_add,add_mul,Finset.sum_add_distrib,map_add]

theorem phi_smul (F : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (c : K) (u : Global K w W s q T) :
    phi F x y (c • u)=c • phi F x y u := by
  unfold phi
  rw [source_smul]
  simp only [resultant_deg1_char2,cC,coeff_C_mul,mul_assoc,← Finset.mul_sum,map_mul,lineShiftHom_CC]
  rw [Algebra.smul_def]; rfl

noncomputable def equations (F : ContactPoly (Polynomial K)) (x : K) (y : K[X])
    (m b J cap : ℕ) : Global K w W s q T →ₗ[K] (Tests m s b J cap → K) where
  toFun u r := c3 (phi F x y u) (2*r.1.1.val) (start m s r.1.1+r.1.2.val) r.2.val
  map_add' u v := by funext r; simp only [phi_add,c3_add,Pi.add_apply]
  map_smul' c u := by funext r; simp only [phi_smul,c3_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]

theorem tests_zero (F : ContactPoly (Polynomial K)) (x : K) (y : K[X]) (m b J H : ℕ)
    (hw : 0< w) (hy : y.natDegree≤ q) (hf : mixed q F≤ H) (u : Global K w W s q T)
    (hu : equations F x y m b J (T+s*H) u=0)
    (i j : ℕ) (hi : i< b) (low : 2*m+3*s≤2*i+j) (high : j≤ J+4*s) :
    ((phi F x y u).coeff j).coeff (2*i)=0 := by
  ext l
  have hlow : start m s i≤ j := by unfold start; omega
  have hj : j-start m s i < J+4*s-start m s i+1 := by omega
  by_cases hl : l< T+s*H+1
  · have hz := congrFun hu (⟨⟨⟨i,hi⟩,⟨j-start m s i,hj⟩⟩,⟨l,hl⟩⟩ : Tests m s b J (T+s*H))
    change (((phi F x y u).coeff (start m s i+(j-start m s i))).coeff (2*i)).coeff l=0 at hz
    simpa only [Nat.add_sub_of_le hlow,coeff_zero] using hz
  · rw [coeff_zero]
    by_contra hn
    have hr := resultant_weight F (source q T u) q H T s hf (source_bounds hw u).2.2.2
    have hwgt := P64C6Weights.lineShift_weight _ x y q (T+s*H) hr hy (2*i) j l hn
    simp only [zero_mul,zero_add,one_mul] at hwgt
    omega

theorem card_tests (m s b J cap : ℕ) (hm : 2*m≤ J+s) (hb : b≤ m) :
    Fintype.card (Tests m s b J cap)=(b*(J+s-2*m+1)+b*(b-1))*(cap+1) := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
  congr 1
  calc _ = ∑ i : Fin b, (J+4*s-start m s i+1) := Finset.sum_congr rfl (fun i _ => Fintype.card_fin _)
       _ = ∑ i ∈ Finset.range b, (J+4*s-start m s i+1) := Fin.sum_univ_eq_sum_range (fun i : ℕ => J+4*s-start m s i+1) b
       _ = _ := B6402QuotientDimension.regular_layers J s m b hm hb

end ProximityPrize.SubmissionBinaryLower.B6402RegularSystem
end UnitOfRegularSystem
