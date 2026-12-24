-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart029
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Ring.Equiv

set_option Elab.async false

section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
open scoped Polynomial
local notation "Poly" => MvPolynomial σ (Polynomial k)
variable [Fintype σ] {w : σ → ℕ} {n m j : ℕ}
namespace Motion
variable {p : MvPolynomial σ (Polynomial k)} {v : σ → MvPolynomial σ (Polynomial k)}
def square (V : Motion w n k) : Motion w (2*n) k where
  base := V.base^2
  drift := C 2 * V.run V.base
  vector := fun i => V.vector i * V.base
  low := V.low.pow _
  low' := ((V.run_bound V.low).scal _).mono (by omega)
  steps := fun i => ((V.steps i).mul V.low).mono (by omega)
theorem on_square (V : Motion w n k) {x : σ → (Polynomial k)}
    (ht : ∀ i, eval x (V.vector i) = eval x V.base * Polynomial.derivative (x i)) :
    V.square.Path x := by
  constructor
  · have ha : eval x (V.run V.base) = eval x V.base * Polynomial.derivative (eval x V.base) := by
      let u := fun i => (C (Polynomial.derivative (x i)) : Poly)
      have he := along_eval u x (by simp [u]) V.base
      rw [←he,run,along,map_add,map_add,map_mul,mul_add,mul_comm _ (eval x (dotC V.base)),
        map_sum,map_sum,Finset.mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [map_mul,map_mul,ht]
      simp only [u,eval_C]
      ring
    change eval x (C 2 * V.run V.base) = Polynomial.derivative (eval x (V.base^2))
    rw [map_mul,eval_C,ha,map_pow,Polynomial.derivative_pow]
    norm_num [map_ofNat]; ring
  · intro i
    change eval x (V.vector i * V.base) = eval x (V.base^2) * _
    rw [map_mul,map_pow,ht]
    ring
variable [DecidableEq σ]
def topStep (i : σ) (v : σ → Poly) (p : Poly) (j : σ) :=
  if j = i then -along v p else v j * pderiv i p
def implicitStep (i : σ) (hv : ∀ j, WeightCap w (w j) (v j)) (hp : WeightCap w n p) :
    Motion w n k where
  base := pderiv i p
  drift := 0
  vector := topStep i v p
  low := (hp.pd i).mono (Nat.sub_le ..)
  low' := WeightCap.zero
  steps := by
    intro j
    rw [topStep]
    split
    · have ha : WeightCap w n (along v p) := by
        apply (hp.via (dotC_support p)).add
        refine WeightCap.sum fun q _ => ?_
        exact (hp.pd_mul (n := 0) q ((hv q).mono (Nat.le_add_right ..))).mono (by omega)
      exact ha.neg.mono (Nat.le_add_left ..)
    · exact (hv j).mul ((hp.pd i).mono (Nat.sub_le ..))
theorem implicit_path (i : σ) (hv : ∀ j, WeightCap w (w j) (v j)) (hp : WeightCap w n p)
    (x : σ → (Polynomial k)) (hz : eval x p = 0) (hi : v i = 0)
    (hs : ∀ j, j ≠ i → eval x (v j) = Polynomial.derivative (x j)) :
    (implicitStep i hv hp).square.Path x := by
  apply on_square
  intro j
  change eval x (topStep i v p j) = eval x (pderiv i p) * _
  rw [topStep]
  split
  next hu =>
    subst j
    let u := fun t => (C (Polynomial.derivative (x t)) : Poly)
    have he := along_eval u x (by simp [u]) p
    rw [hz,map_zero,along,map_add,map_sum] at he
    rw [map_neg,along,map_add,map_sum]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he ⊢
    have hsum : (∑ j ∈ univ.erase i, eval x (pderiv j p * v j)) =
        ∑ j ∈ univ.erase i, eval x (pderiv j p * u j) := by
      refine sum_congr rfl fun j hj => ?_
      rw [map_mul,map_mul,hs _ (mem_erase.mp hj).1]
      simp [u]
    rw [hi,mul_zero,map_zero,zero_add,hsum]
    rw [map_mul,show eval x (u i) = Polynomial.derivative (x i) by simp [u]] at he
    linear_combination -he
  next hn => rw [map_mul,hs _ hn,mul_comm]
end Motion
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open Polynomial Finset
open scoped Classical
variable {k ι : Type*} [Field k] [Fintype ι] {x : ι → k} {a : k} {M D : ℕ}
theorem mixed_zero (hx : Function.Injective x) (ha : ∀ i, x i ≠ a)
    (hd : D < M + Fintype.card ι) {p : k[X]} (hp : p.natDegree ≤ D)
    (hs : ∀ j : Fin M, eval a (hasseDeriv j.val p) = 0)
    (ht : ∀ i, eval (x i) p = 0) : p = 0 := by
  have h : (X-C a)^M ∣ p := by
    rw [← X_pow_dvd_taylor_iff_X_sub_C_pow_dvd, X_pow_dvd_iff]
    intro j hj
    rw [taylor_coeff]; exact hs ⟨j,hj⟩
  obtain ⟨q,rfl⟩ := h
  by_cases hq : q = 0
  · simp [hq]
  rw [natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero a)) hq, natDegree_pow,
    natDegree_X_sub_C] at hp
  exfalso
  apply hq
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero q hx _ (by omega)
  intro i
  have hi := ht i
  rw [eval_mul,eval_pow,eval_sub,eval_X,eval_C] at hi
  exact (mul_eq_zero.mp hi).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr (ha i)))
theorem row_repr (φ : (ι → k) →ₗ[k] k) :
    ∃ c : ι → k, ∀ v, φ v = ∑ i, c i * v i := by
  refine ⟨fun i => φ (Pi.single i 1),fun v => ?_⟩
  have hv : v = ∑ i, v i • (Pi.single i 1 : ι → k) := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi.symm]
    · simp
  conv_lhs => rw [hv,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,mul_comm]
theorem mixed_read (hx : Function.Injective x) (ha : ∀ i, x i ≠ a)
    (hd : D < M + Fintype.card ι) (t : k) :
    ∃ (A : Fin M → k) (B : ι → k), ∀ p : k[X], p.natDegree ≤ D →
      eval t p = (∑ j, A j * eval a (hasseDeriv j.val p)) + ∑ i, B i * eval (x i) p := by
  let U := degreeLE k D
  let F : U →ₗ[k] (Fin M ⊕ ι → k) :=
    LinearMap.pi (fun i => (Sum.elim
      (fun j : Fin M => (leval a).comp (hasseDeriv j.val))
      (fun b => leval (x b)) i).comp U.subtype)
  have hi : F.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply Subtype.ext
    have hq : v.val.natDegree ≤ D := natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp v.property)
    exact mixed_zero hx ha hd hq (fun j => congrFun hv (Sum.inl j))
      (fun i => congrFun hv (Sum.inr i))
  obtain ⟨g,hg⟩ := F.exists_leftInverse_of_injective hi
  obtain ⟨c,hc⟩ := row_repr ((leval t).comp (U.subtype.comp g))
  refine ⟨c ∘ Sum.inl, c ∘ Sum.inr,fun p hp => ?_⟩
  let v : U := ⟨p,mem_degreeLE.mpr (natDegree_le_iff_degree_le.mp hp)⟩
  have h := hc (F v)
  have he : g (F v) = v := DFunLike.congr_fun hg v
  rw [LinearMap.comp_apply,LinearMap.comp_apply,he,Fintype.sum_sum_type] at h
  exact h
end Koala73.Geometry
end
end

section
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
namespace Koala73.RectNum73
private def U (d v : ℕ) : ℕ :=
  match d with
  | 0 => v
  | 1 => (0x20c120401fc01f411ec31e461dca1d4f1cd51c5c1be41b6d1af71a821a0e199b192918b8184817d9176b16fe1692162715bd155414ec1485141f13ba135612f31291123011d01171111310b6105a0fff0fa50f4c0ef40e9d0e470df20d9e0d4b0cf90ca80c580c090bbb0b6e0b220ad70a8d0a4409fc09b5096f092a08e608a30861082007e007a10763072606ea06af0675063c060405cd05970562052e04fb04c9049804680439040b03de03b20387035d0334030c02e502bf029a027602530231021001f001d101b30196017a015f0145012c011400fd00e700d200be00ab0099008800780069005b004e00420037002d0024001c0015000f000a0006000300010000 >>> (16 * v)) % 65536
  | 2 => (0x2d3612c2e02b2a02a2a0292e02835f2741d2651925653247ca2397e22b6e21d9a21001202a31f57f1e8951dbe41cf6c1c32c1b7241ab5319fb9194551892717e2e1736a168da15e7e1545514a5f1409b1370912da81247811b78112a810a07101950f9510f13b0e9520e1960da060d2a20cb690c45b0bd770b6bd0b02c0a9c40a38409d6c0977b091b108c0d0868f0813607c02076f20720606d3d068970641305fb105b70057500535004f7004baf0480d044890412303dda03aae0379e034aa031d102f1302c6f029e5027740251c022dc020b401ea301ca901ac5018f70173e0159a0140a0128e0112500fcf00e8b00d5900c3800b2800a28009380085700785006c10060b00562004c600436003b200339002cb002670020d001bc0017400134000fc000cb000a10007d0005f000460003200022000160000d00007000030000100000 >>> (20 * v)) % 1048576
  | _ => 0
def cut (v : ℕ) : ℕ := (0x10101010101020202020303030304040405050506060607070708080909090a0a0b0b0b0c0c0d0d0e0e0f0f1010111112121313141415151617171818191a1a1b1b1c1d1d1e1f1f20212122232324252626272829292a2b2c2d2e2e2f30313233343536373738393a3b3c3d3e3f404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f606162636437373737373737373737373737373737373737373737373737373737 >>> (8 * v)) % 256
private theorem valid : TableOK U 2 129 :=
  tableOK_of_check (by decide +kernel)
theorem shifted :
    262144 * billShift 2 55 178 129 3706814 cut < srcShift 2 55 178 22774563 127606 3706814 := by
  have hs : allNat (fun q => decide (129 + 55 - q - cut q ≤ 129)) (178+1) := by decide +kernel
  rw [← fastShiftBill_eq valid (by decide) hs,← fastShiftSource_eq valid (by decide)]
  decide +kernel
end Koala73.RectNum73
end

section
@[instance high] abbrev ringHomAddMonoidHomClassShortcut {α β : Type*} [NonAssocSemiring α]
    [NonAssocSemiring β] : AddMonoidHomClass (α →+* β) α β := RingHomClass.toAddMonoidHomClass
@[instance high] abbrev ringHomMonoidHomClassShortcut {α β : Type*} [NonAssocSemiring α]
    [NonAssocSemiring β] : MonoidHomClass (α →+* β) α β := RingHomClass.toMonoidHomClass
@[instance high] abbrev ringEquivAddMonoidHomClassShortcut {α β : Type*} [NonAssocSemiring α]
    [NonAssocSemiring β] : AddMonoidHomClass (α ≃+* β) α β := RingHomClass.toAddMonoidHomClass
@[instance high] abbrev ringEquivMonoidHomClassShortcut {α β : Type*} [NonAssocSemiring α]
    [NonAssocSemiring β] : MonoidHomClass (α ≃+* β) α β := RingHomClass.toMonoidHomClass
end
