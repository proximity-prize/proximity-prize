import ProximityPrize.SubmissionBinaryLower.GroupOfLocatorSpectrum6422
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeAlphaTerminalPowerOrders6407
import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430

-- Source unit TerminalLocator6422.lean
section UnitOfTerminalLocator6422
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace

open Polynomial B6401Params B6407Table4Common B6407ExteriorNative B6422Locator
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

theorem vanishing_between_powers (h : K[X]) (j i : ℕ)
    (hi : 0 < i) (hlt : i < 2^j) : (h^(2^j)).coeff i = 0 := by
  have eq : h = ∑ n ∈ h.support, monomial n (h.coeff n) := h.sum_monomial_eq.symm
  rw [eq, sum_pow_char_pow, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro n _
  have ne : n * 2^j ≠ i := by
    by_cases z : n=0
    · simpa [z] using hi.ne
    have := Nat.le_mul_of_pos_left (2^j) (Nat.pos_of_ne_zero z)
    omega
  rw [monomial_pow, coeff_monomial]
  simp [Ne.symm ne]

private theorem low_degree (f low high : K[X]) (j : ℕ) (hj : j ≤ 19)
    (spec : allCoeffs f) (lin : IsLinearized f)
    (small : 0 < low.natDegree ∧ low.natDegree < 2^(j+2))
    (split : f = low+high^(2^(j+2))) : low.natDegree = 2^(j+1) := by
  have hc (i : ℕ) (hi : 0 < i) (hlt : i < 2^(j+2)) : f.coeff i = low.coeff i := by
    rw [split, coeff_add, vanishing_between_powers _ _ _ hi hlt, add_zero]
  apply le_antisymm
  · have nz : f.coeff low.natDegree ≠ 0 := by
      rw [hc _ small.1 small.2]
      exact leadingCoeff_ne_zero.mpr (fun z => small.1.ne' (by rw [z, natDegree_zero]))
    obtain ⟨n, hn⟩ := lin _ nz
    have ht := small.2
    rw [hn] at ht ⊢
    have hle := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp ht
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have nz := spec (j+1) (by omega)
    rw [hc _ (by positivity) (Nat.pow_lt_pow_right (by decide) (by omega))] at nz
    exact le_natDegree_of_ne_zero nz

theorem native_locator_exact_split (j : ℕ) (hj : j ≤ 19) : ∃ low high : K[X],
    low.natDegree = 2^(j+1) ∧ high.derivative.natDegree ≤ 0 ∧ Ndom=low+high^(2^(j+2)) := by
  obtain ⟨low, high, lo, hi, d, split⟩ := native_locator_power_split (j+2) (by omega)
  have lin : IsLinearized Ndom := Eq.mp (congrArg IsLinearized subDomPoly_21)
    (subDomPoly_linearized_and_coeff1 21 le_rfl).1
  exact ⟨low, high, low_degree Ndom low high j hj locator_coeff_ne lin ⟨lo, hi⟩ split, d, split⟩

private theorem source_exact (j : ℕ) (M low high a e source : K[X]) (en : e≠0)
    (ld : low.natDegree = 2^(j+1)) (split : M=low+high^(2^(j+2)))
    (eq : source=M*e^(2^(j+2))+a^(2^(j+2))) :
    source.natDegree = max (2^(j+1)+2^(j+2)*e.natDegree)
      (2^(j+2)*(a+high*e).natDegree) := by
  let u := low*e^(2^(j+2))
  let v := (a+high*e)^(2^(j+2))
  have lt : (2:ℕ)^(j+1) < 2^(j+2) := Nat.pow_lt_pow_right (by decide) (by omega)
  have pos : 0 < (2:ℕ)^(j+1) := by positivity
  have ln : low ≠ 0 := fun z => pos.ne (by rw [← ld, z, natDegree_zero])
  have du : u.natDegree=2^(j+1)+2^(j+2)*e.natDegree := by
    unfold u
    rw [natDegree_mul ln (pow_ne_zero _ en), natDegree_pow, ld]
  have dv : v.natDegree=2^(j+2)*(a+high*e).natDegree := natDegree_pow _ _
  have form : source=u+v := by
    rw [eq,split]
    unfold u v
    rw [add_pow_char_pow _ _ 2 (j+2), mul_pow]
    ring
  have diff : u.natDegree≠v.natDegree := by
    intro h
    have he := congrArg (fun n : ℕ => n%(2^(j+2))) h
    rw [du,dv,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt,Nat.mul_mod_right] at he
    exact pos.ne' he
  rw [form, ← du, ← dv]
  rcases lt_or_gt_of_ne diff with h|h
  · rw [natDegree_add_eq_right_of_natDegree_lt h, max_eq_right h.le]
  · rw [natDegree_add_eq_left_of_natDegree_lt h, max_eq_left h.le]

namespace NativeAlphaData

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem locator_height_le_6422 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (bn : D.gj 1≠0) (width : D.W_F+1-5*wY+2*(D.n0+D.n1)<469000)
    (j : ℕ) (a e : K[X]) (gd : A.secondG B = a ^ (2 ^ j)) (ed : B.den = e ^ (2 ^ j)) :
    j ≤ 19 := by
  have dg := (A.second_G_degree B bn width).2
  rw [gd, ed, natDegree_pow, natDegree_pow] at dg
  have hf : 2^j * (a.natDegree-e.natDegree) = 524288 := by
    rw [Nat.mul_sub, dg]
    omega
  have bound : (2:ℕ)^j ≤ 2^19 :=
    Nat.le_of_dvd (by decide : 0 < 524288) ⟨_,hf.symm⟩
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp bound

theorem locator_degree_exact_6422 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (a e : K[X]) (gd : A.secondG B = a ^ (2 ^ j)) (ed : B.den = e ^ (2 ^ j))
    (low high : K[X]) (ld : low.natDegree = 2^(j+1)) (split : Ndom=low+high^(2^(j+2))) :
    (alphaY (C A.eta) B.num B.den).natDegree =
      max (2 * 2^j + 4 * B.den.natDegree) (2^(j+2)*(a+high*e).natDegree) := by
  let H := (2 : ℕ) ^ j
  let Y₁ := alphaY (C A.eta) B.num B.den
  let source := (C A.gamma) ^ 4 * Y₁
  have en : e ≠ 0 := fun z => B.den_ne (by rw [ed, z, zero_pow (by positivity)])
  have Y_ne : Y₁ ≠ 0 := (alphaY_separable (c := C A.eta) B.coprime).ne_zero
  have sd : source.natDegree = Y₁.natDegree := by
    unfold source
    rw [natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne, natDegree_pow, natDegree_C]
    omega
  have powEq : (2 : ℕ) ^ (j + 2) = H * 4 := by
    unfold H
    rw [pow_add]
    rfl
  have eq : source = Ndom * e ^ (2 ^ (j + 2)) + a ^ (2 ^ (j + 2)) := by
    have loc : Ndom * B.den ^ 4 = source + (A.secondG B) ^ 4 := B.locator
    rw [gd, ed, ← pow_mul, ← pow_mul, ← powEq] at loc
    linear_combination -loc - (a ^ (2 ^ (j + 2))) * CharTwo.two_eq_zero (R := K[X])
  have deg := source_exact j Ndom low high a e source en ld split eq
  have de : 2^(j+1)+2^(j+2)*e.natDegree = 2*2^j + 4*B.den.natDegree := by
    rw [ed, natDegree_pow, pow_succ, powEq]
    unfold H
    ring
  rw [sd, de] at deg
  exact deg

end NativeAlphaData

end ProximityPrize.SubmissionBinaryLower.B6407NativePlace

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
set_option autoImplicit false
set_option maxHeartbeats 500000
local notation "K" => BinaryIRSProfile.Field
local notation "E" => FractionRing K[X]
attribute [local irreducible] Ndom

variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem terminal_locator_height_6422 (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (r : K[X]) (bn : D.gj 1 ≠ 0)
    (width : D.W_F + 1 - 5 * wY + 2 * (D.n0 + D.n1) < 469000)
    (j : ℕ) (a e : K[X]) (gd : A.secondG B = a ^ (2 ^ j)) (ed : B.den = e ^ (2 ^ j)) :
    2 * terminalCoordinates A B r 18 + 2 * (2:ℚ)^j ≤ terminalCoordinates A B r 15 := by
  have hj := A.locator_height_le_6422 B bn width j a e gd ed
  obtain ⟨low, high, ld, _, split⟩ := native_locator_exact_split j hj
  have deg := A.locator_degree_exact_6422 B j a e gd ed low high ld split
  have lb : 2 * 2^j + 4 * B.den.natDegree ≤ (alphaY (C A.eta) B.num B.den).natDegree := by
    rw [deg]
    exact le_max_left _ _
  have odd := congrArg spatialDegree B.odd_eq
  have dn : planeMap B.den ≠ 0 :=
    (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr B.den_ne
  rw [spatialDegree_mul B.next_ne (pow_ne_zero _ dn), spatialDegree_pow dn, spatialDegree_algebraMap] at odd
  have o := congrArg (fun n : ℤ => (n : ℚ)) odd
  have y := congrArg (fun n : ℤ => (n : ℚ)) (A.second_layer_degree_eq B)
  have lower : 2 * (2:ℚ)^j + 4 * (B.den.natDegree : ℚ) ≤
      ((alphaY (C A.eta) B.num B.den).natDegree : ℚ) := by exact_mod_cast lb
  change 2 * (spatialDegree (rationalOdd A.layer.next) : ℚ) + 2 * (2:ℚ)^j ≤
    (spatialDegree A.layer.next : ℚ)
  push_cast at o y
  linarith only [lower, o, y]

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
end UnitOfTerminalLocator6422

-- Source unit AlphaWallJoint6436.lean
section UnitOfAlphaWallJoint6436
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R

open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

section GlobalBridge

local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK

theorem one_le_allowance_6436 {D : KerD45Data} (x : L) :
    orderOneCredit D x ≤ squarePolarAllowance D x := by
  unfold orderOneCredit squarePolarAllowance
  by_cases h : x ∈ orderOneSites D
  · obtain ⟨i, hi, hx⟩ := Finset.mem_map.mp h
    have hki : D.k i = 1 := (Finset.mem_filter.mp hi).2
    rw [ite_eq_left h, ite_eq_left]
    exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hx⟩
  · rw [ite_eq_right h]
    split <;> decide

theorem extended_constant_zero_6436 (x : L) (P : K[X]) (d : P.natDegree=0) :
    ord x (ext (planeMap P))=0 := by
  rw [extended_polynomial_order]
  have h := (sum_rootMultiplicity_le_natDegree (W := P.map jK) {x}).trans natDegree_map_le
  rw [Finset.sum_singleton,d] at h
  omega

theorem joint_sites_6436 (J Y₂ : K[X]) (j : ℕ) (Jn : J ≠ 0) (Ys : Y₂.Separable)
    (cut : ∃ c : K, J - C c * Y₂ ≠ 0 ∧ (J - C c * Y₂).natDegree ≤ 512)
    (sites : Finset L) :
    (∑ x ∈ sites, if 0 < ord x (ext (planeMap (J ^ (2^j)))) then
      ord x (ext (planeMap Y₂)) else 0) ≤ (512:ℤ) := by
  obtain ⟨c,hn,hd⟩ := cut
  let U := (J - C c * Y₂).map jK
  have um : U ≠ 0 := (Polynomial.map_ne_zero_iff (jK).injective).mpr hn
  apply le_trans (b := ∑ x ∈ sites, ((U.rootMultiplicity x):ℤ))
  · apply Finset.sum_le_sum
    intro x _
    rw [extended_polynomial_order,extended_polynomial_order]
    split
    · next pos =>
        have pos' : 0 < ((J ^ (2^j)).map jK).rootMultiplicity x := by omega
        have hr : (((J ^ (2^j)).map jK).eval x) = 0 :=
          (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr
            (pow_ne_zero _ Jn))).mp pos'
        rw [Polynomial.map_pow,eval_pow] at hr
        have jz : (J.map jK).eval x = 0 := by
          by_contra ne
          exact (pow_ne_zero _ ne) hr
        by_cases hy : 0 < (Y₂.map jK).rootMultiplicity x
        · have yz : (Y₂.map jK).eval x = 0 :=
            (rootMultiplicity_pos (Ys.map (f:=jK)).ne_zero).mp hy
          have uz : U.eval x = 0 := by
            simp only [U,Polynomial.map_sub,Polynomial.map_mul,eval_sub,eval_mul,jz,yz,
              mul_zero,sub_zero]
          have up := (rootMultiplicity_pos um).mpr (show U.IsRoot x from uz)
          have yp := rootMultiplicity_le_one_of_separable (Ys.map (f:=jK)) x
          omega
        omega
    · omega
  · exact_mod_cast (sum_rootMultiplicity_le_natDegree (W := U) sites).trans
      (natDegree_map_le.trans hd)

end GlobalBridge

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end UnitOfAlphaWallJoint6436

-- Source unit TerminalJetWitness44.lean
section UnitOfTerminalJetWitness44
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open B6444Field
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section

def Mass (G U : K[X]) (sites : Finset L) : ℤ :=
  ∑ x ∈ sites, if 0 < ord x (ext (planeMap G)) then ord x (ext (planeMap U)) else 0

def Witness (S : Source K) (B : ℕ) : Prop :=
  ∃ (r : ℕ), 0< r ∧ ∃ q : L[X], q≠0 ∧ q.natDegree < (B+1)*r ∧
    ∀ x : L, (S.J.map jK).eval x=0 → (S.U.map jK).eval x=0 → r≤ q.rootMultiplicity x

variable {S : Source K} {P D : ℕ} {h l p : K[X]}

theorem Frame.witness (f : Frame S P D h l p) {B : ℕ} (a : Cut S B) :
    Witness S B := by
  obtain ⟨r,rp,q,qn,qd,eq⟩ := a
  have ne := (Polynomial.map_ne_zero_iff (jK).injective).mpr qn
  refine ⟨r,rp,q.map jK,ne,natDegree_map_le.trans_lt qd,?_⟩
  intro x hx hy
  have en : (S.e.map jK).eval x≠0 := by
    intro z
    obtain ⟨u,v,w⟩ := f.red
    have wz := congrArg (fun A : K[X] => (A.map jK).eval x) w
    simp [hx,z] at wz
  exact (le_rootMultiplicity_iff ne).mpr (Universal.mul S r q eq jK x hx hy en)

theorem Frame.single {xs ys : List BF64}
    (f : Frame S P D (linear emb xs) (linear emb ys) p)
    (dx : S.e.natDegree=0) (dp : p.natDegree=0)
    (inj : ∀ x : L, leval ((jK).comp emb) ys x = 0 → leval ((jK).comp emb) xs x = 0 → x=0) :
    Witness S 1 := by
  let common (x : L) := (S.J.map jK).eval x=0 ∧ (S.U.map jK).eval x=0
  by_cases hn : ∃ x : L, common x
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨q,dq,_,_,hv,hu⟩ := normalize f dx
    obtain ⟨b,hb⟩ := natDegree_eq_zero.mp (show q.natDegree=0 by omega)
    rw [←hb] at hv hu
    have unit (y : L) (hy : common y) : IsUnit (S.e.eval₂ jK y) := by
      obtain ⟨d,hd⟩ := natDegree_eq_zero.mp dx
      have nd : d≠0 := by intro z;apply f.en; rw [←hd,z,map_zero]
      rw [←hd,eval₂_C]
      exact (isUnit_iff_ne_zero.mpr nd).map jK
    have value (y : L) (hy : common y) :
        leval ((jK).comp emb) ys y= -jK b ^ P ∧ leval ((jK).comp emb) xs y= -jK b := by
      have jz : S.J.eval₂ jK y=0 := by rw [←eval_map];exact hy.1
      have uz : S.U.eval₂ jK y=0 := by rw [←eval_map];exact hy.2
      have a := hu L jK y 0 (by simp) jz uz (unit y hy)
      have c := hv L jK y 0 (by simp) jz uz (unit y hy)
      simp only [add_zero,map_add,map_pow,eval₂RingHom] at a c
      constructor
      · apply eq_neg_of_add_eq_zero_left
        rw [←linear_eval]
        simpa using a
      · apply eq_neg_of_add_eq_zero_left
        rw [←linear_eval]
        simpa using c
    have pn : (Polynomial.X : L[X])-C x≠0 := X_sub_C_ne_zero _
    refine ⟨1,by decide,Polynomial.X-C x,pn,by rw [natDegree_X_sub_C];decide,?_⟩
    intro y jy uy
    have a := value x hx
    have b' := value y ⟨jy,uy⟩
    have zero : x+y=0 := by
      apply inj
      · rw [ladd,a.1,b'.1,CharTwo.add_self_eq_zero]
      rw [ladd,a.2,b'.2,CharTwo.add_self_eq_zero]
    have eq : y=x := by
      have e := eq_neg_of_add_eq_zero_left (by rw [add_comm];exact zero : y+x=0)
      simpa only [CharTwo.neg_eq] using e
    rw [eq,le_rootMultiplicity_iff pn,pow_one]
  refine ⟨1,by decide,1,one_ne_zero,by rw [natDegree_one];decide,?_⟩
  exact fun x hx hy => (hn ⟨x,hx,hy⟩).elim

theorem Frame.bound (f : Frame S P D h l p) (j : ℕ) (U : K[X])
    (ys : U.Separable) (γ : K) (eq : S.U=C γ*U) {B : ℕ} (w : Witness S B)
    (sites : Finset L) : Mass (S.J^(2^j)) U sites ≤ (B:ℤ) := by
  obtain ⟨r,rp,q,qn,qd,cut⟩ := w
  have cap : (r:ℤ)*Mass (S.J^(2^j)) U sites ≤ (q.natDegree:ℤ) := by
    unfold Mass
    rw [Finset.mul_sum]
    apply le_trans (b := ∑ x ∈ sites, ((q.rootMultiplicity x):ℤ))
    · apply Finset.sum_le_sum
      intro x _
      rw [extended_polynomial_order,extended_polynomial_order]
      split
      · next pos =>
          have pos' : 0 < ((S.J ^ (2^j)).map jK).rootMultiplicity x := by omega
          have hr : (((S.J ^ (2^j)).map jK).eval x) = 0 :=
            (rootMultiplicity_pos ((Polynomial.map_ne_zero_iff (jK).injective).mpr
              (pow_ne_zero _ f.jn))).mp pos'
          rw [Polynomial.map_pow,eval_pow] at hr
          have jz : (S.J.map jK).eval x = 0 := by
            by_contra ne
            exact (pow_ne_zero _ ne) hr
          by_cases hy : 0 < (U.map jK).rootMultiplicity x
          · have yz : (U.map jK).eval x = 0 :=
              (rootMultiplicity_pos (ys.map (f:=jK)).ne_zero).mp hy
            have up := cut x jz (by simp [eq,yz])
            have yp := rootMultiplicity_le_one_of_separable (ys.map (f:=jK)) x
            rw [show (U.map jK).rootMultiplicity x=1 by omega]
            simpa using (Int.ofNat_le.mpr up)
          rw [show (U.map jK).rootMultiplicity x=0 by omega]
          simp
      simp
    · exact_mod_cast sum_rootMultiplicity_le_natDegree (W := q) sites
  have upper : (q.natDegree:ℤ)<((B:ℤ)+1)*r := by exact_mod_cast qd
  by_contra! h
  have h1 : (B:ℤ)+1 ≤ Mass (S.J^(2^j)) U sites := by omega
  linarith only [cap,upper,mul_le_mul_of_nonneg_left h1 (show 0≤(r:ℤ) by omega)]
end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end UnitOfTerminalJetWitness44

-- Source unit TerminalJetNative44.lean
section UnitOfTerminalJetNative44
namespace ProximityPrize.SubmissionBinaryLower.B6444Jet
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace B6430Wall1R
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
open B6444Field
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
local notation "emb" => (algebraMap BF64 K)
attribute [local irreducible] Ndom
noncomputable section


variable {D : KerD45Data} {s : KerD45Syzygy D} {p q : K[X]} {R T : E}

theorem prepare (A : NativeAlphaData s p q R T)
    (B : AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
    (j : ℕ) (J e : K[X]) (jn : J≠0) (en : e≠0)
    (gd : A.secondG B=J^(2^j)) (ed : B.den=e^(2^j))
    (num : 2^j * J.natDegree = 524288+B.den.natDegree)
    (sites : Finset L)
    (lo hi : List BF64) (D0 : ℕ) (hD : 2^j*D0=524288)
    (ld : (linear emb lo).natDegree=2^(j+1))
    (split : Ndom=linear emb lo+(linear emb hi)^(2^(j+2))) :
    let U := alphaY (C A.eta) B.num B.den
    ∃ (S : Source K) (a : K[X]),
     Frame S (2^(j+2)) D0 (linear emb hi) (linear emb lo) a ∧
     S.U.natDegree=U.natDegree ∧ B.den.natDegree=2^j*S.e.natDegree ∧
     ∀ M : ℕ, Witness S M → Mass (A.secondG B) U sites≤(M:ℤ) := by
  intro U
  let a := J+linear emb hi*e
  let g := A.gamma^4
  let V := C g * U
  let S : Source K := ⟨e,J,V,2^(j+2)⟩
  have ys : U.Separable := alphaY_separable (c:=C A.eta) B.coprime
  have gn : g≠0 := pow_ne_zero _ A.gamma_ne
  have un : V≠0 := mul_ne_zero (C_ne_zero.mpr gn) ys.ne_zero
  have vd : V.natDegree=U.natDegree := natDegree_C_mul gn
  have de : B.den.natDegree = 2^j*e.natDegree := by rw [ed,natDegree_pow]
  have jd : J.natDegree=e.natDegree+D0 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<(2:ℕ)^j by positivity)
    rw [num,Nat.mul_add,hD,de,Nat.add_comm]
  have red : IsCoprime J e := by
    have rr := A.second_G_reduced B
    rw [gd,ed] at rr
    exact (IsCoprime.pow_iff (by positivity) (by positivity)).mp rr
  have loc : V=Ndom*e^(2^(j+2))+J^(2^(j+2)) := by
    have loc : Ndom * B.den ^ 4 = (C A.gamma)^4 * U + (A.secondG B)^4 := B.locator
    rw [gd,ed,← pow_mul,← pow_mul,show (2:ℕ)^j*4=2^(j+2) by rw [pow_add];rfl] at loc
    unfold V g
    rw [map_pow]
    linear_combination -loc - J ^ (2 ^ (j+2)) * CharTwo.two_eq_zero (R := K[X])
  have redU : IsCoprime V (e^(2^(j+2))) := by
    have r : IsCoprime (J^(2^(j+2))) (e^(2^(j+2))) := red.pow
    obtain ⟨u,v,eq⟩ := r
    refine ⟨u,v-u*Ndom,?_⟩
    rw [loc]
    linear_combination eq
  have ej : J=linear emb hi*e+a := by
    unfold a
    linear_combination -(linear emb hi*e)*CharTwo.two_eq_zero (R:=K[X])
  have eu : V=linear emb lo*e^(2^(j+2))+a^(2^(j+2)) := by
    unfold a
    rw [loc,split,add_pow_char_pow _ _ 2,mul_pow]
    ring
  have du : V.natDegree=max (2^(j+2)*e.natDegree+2^(j+2)/2) (2^(j+2)*a.natDegree) := by
    have dx := A.locator_degree_exact_6422 B j J e gd ed (linear emb lo) (linear emb hi) ld split
    rw [vd]
    change (alphaY (C A.eta) B.num B.den).natDegree=_
    rw [dx,de,show (2:ℕ)^(j+2)=2^j*4 by rw [pow_add];rfl,
      show (2:ℕ)^j*4/2=2*2^j by omega,show 2^j*4*e.natDegree=4*(2^j*e.natDegree) by ring,
      Nat.add_comm]
  have frame : Frame S (2^(j+2)) D0 (linear emb hi) (linear emb lo) a :=
    ⟨rfl,⟨j+2,rfl⟩,jn,en,un,red,redU,add_linear _ _,add_linear _ _,ej,eu,jd,du⟩
  refine ⟨S,a,frame,vd,de,?_⟩
  intro M hm
  rw [gd]
  exact frame.bound j U ys g rfl hm sites

end
end ProximityPrize.SubmissionBinaryLower.B6444Jet
end UnitOfTerminalJetNative44
