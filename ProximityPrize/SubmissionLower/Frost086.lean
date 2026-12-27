-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Frost085
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewOrder71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Matrix Finset Koala73.Geometry
open scoped Classical
variable {E σ : Type} [Field E] {m n a b k d r : ℕ} {s : σ → E}
variable {D : MvPolynomial σ E} {V W : Polynomial (MvPolynomial σ E)} {P Q H : Polynomial E}
def factorRow (c : E) (H : Polynomial E) (i : ℕ) : Polynomial E →ₗ[E] E :=
  c^i • (lcoeff E i ∘ₗ LinearMap.mulLeft E H)
structure Short (P Q : Polynomial E) (a b d : ℕ) : Prop where
  left : P.natDegree + a ≤ d
  right : Q.natDegree + b ≤ d
theorem Short.bound (h : Short P Q a b d) (j : Col a b) :
    (pairColumns P Q j).natDegree < d := by
  cases j with
  | inl j =>
    change (P*Polynomial.X^(j:ℕ)).natDegree < _
    exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow];have := h.left;omega)
  | inr j =>
    change (Q*Polynomial.X^(j:ℕ)).natDegree < _
    exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow];have := h.right;omega)
namespace Trace
theorem factors (h : Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
    {i : ℕ} (hi : i < n) (j : Col a b) :
    MvPolynomial.eval s (D^index j * shiftRow V W i j) =
      factorRow (MvPolynomial.eval s D) H i (pairColumns P Q j) := by
  rw [h.row hi]
  cases j with
  | inl j =>
    change _ * ((H*P)*Polynomial.X^(j:ℕ)).coeff i =
      _ * (H*(P*Polynomial.X^(j:ℕ))).coeff i
    rw [mul_assoc]
  | inr j =>
    change _ * ((H*Q)*Polynomial.X^(j:ℕ)).coeff i =
      _ * (H*(Q*Polynomial.X^(j:ℕ))).coeff i
    rw [mul_assoc]
theorem square_order (h : Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
    (hn : a+b ≤ n) (hd : Short P Q a b d) (he : d+r ≤ a+b) :
    (square V W a b).det ∈ thick s r := by
  have hne : MvPolynomial.eval s (∏ j : Col a b, D^index j) ≠ 0 := by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun i _ => by rw [map_pow]; exact pow_ne_zero _ h.unit
  apply Koala73.Window.cancel hne
  rw [←det_weighed]
  refine row_defect (fun i => factorRow (MvPolynomial.eval s D) H (finSumFinEquiv i))
    (pairColumns P Q) (fun i j => factors h ((finSumFinEquiv i).isLt.trans_le hn) _)
    hd.bound (by simpa using he)
theorem stack_order (h : Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
    (hn : m ≤ n) (hd : Short P Q a b d) (he : d+r ≤ m)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) (N : Matrix (Fin k) (Col a b) (MvPolynomial σ E)) :
    stackDet e (panel D V W a b m) N ∈ thick s r := by
  refine stack_defect e N (fun i => factorRow (MvPolynomial.eval s D) H i)
    (pairColumns P Q) (fun i j => factors h (i.isLt.trans_le hn) _) hd.bound ?_
  simpa using he
theorem miss_order (h : Presents (MvPolynomial.eval s) D V W (H*P) (H*Q) n)
    (hn : m ≤ n) (hd : Short P Q a b d) (he : d+r ≤ m+k)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) (c : E) :
    stackDet e (panel D V W a b m)
      ((completion P Q (fun i : Fin k => jetRow c i) a b).map MvPolynomial.C) ∈
        thick s r := by
  refine stack_full_defect e (fun i => factorRow (MvPolynomial.eval s D) H i)
    (fun i => jetRow c i) (pairColumns P Q) (fun i j => factors h (i.isLt.trans_le hn) _)
    (fun i j => ?_) hd.bound (by simpa using he)
  rw [Matrix.map_apply,MvPolynomial.eval_C]
  rfl
end Trace
end Dew71
end
end

/- AtlasDewCommon71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical
variable {E F σ : Type} [Field E] [Field F] {D : MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)} {V W A B : Polynomial F}
  {d x k a b m n t r : ℕ} {s : σ → E}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}
def Near (φ : MvPolynomial σ E →+* F) (s : σ → E) (n : ℕ)
    (P : MvPolynomial σ E) : Prop :=
  P ∈ RingHom.ker φ ⊔ thick s n
theorem Near.cancel {p q : MvPolynomial σ E} (h : Near φ s n (q*p))
    (hu : MvPolynomial.eval s q ≠ 0) : Near φ s n p := by
  induction n with
  | zero =>
    apply Ideal.mem_sup_right
    exact in_thick.mpr fun i hi => (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    have h₀ := ih ((sup_le_sup_left (thick_anti s (Nat.le_succ n)) _) h)
    have hv : MvPolynomial.C (MvPolynomial.eval s q)-q ∈ thick s 1 := by
      rw [thick_one,MvPolynomial.aeval_eq_eval,map_sub,MvPolynomial.eval_C,sub_self]
    obtain ⟨u,hu',v,hv',he⟩ := Submodule.mem_sup.mp h₀
    have h₁ : Near φ s (n+1) (p*(MvPolynomial.C (MvPolynomial.eval s q)-q)) := by
      rw [←he,add_mul]
      exact Submodule.mem_sup.mpr
        ⟨_,Ideal.mul_mem_right _ _ hu',_,thick_mul hv' hv,rfl⟩
    have h₂ := Ideal.mul_mem_left (RingHom.ker φ ⊔ thick s (n+1))
      (MvPolynomial.C ((MvPolynomial.eval s q)⁻¹)) (Ideal.add_mem _ h₁ h)
    rwa [mul_comm p,sub_mul,sub_add_cancel,←mul_assoc,←map_mul,inv_mul_cancel₀ hu,
      map_one,one_mul] at h₂
theorem near_of_equal {p q : MvPolynomial σ E}
    (he : φ p = φ q) (h : q ∈ thick s n) : Near φ s n p := by
  have hh : p-q ∈ RingHom.ker φ := by rw [RingHom.mem_ker,map_sub,he,sub_self]
  exact Submodule.mem_sup.mpr ⟨_,hh,_,h,sub_add_cancel _ _⟩
structure Common (φ : MvPolynomial σ E →+* F) (ρ : E →+* F)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) (D : MvPolynomial σ E)
    (P Q : Polynomial (MvPolynomial σ E)) (A B : Polynomial F) where
  coeff : ∀ y, φ (MvPolynomial.C y) = ρ y
  unit : φ D ≠ 0
  capA : A.natDegree+k ≤ a
  capB : B.natDegree+k ≤ b
  c : F
  ne : c ≠ 0
  mul : ∀ N : Matrix (Fin k) (Col a b) E,
    φ (stackDet e (panel D P Q a b m) (N.map MvPolynomial.C)) =
      c * (N.map ρ * shifts A B a b k).det
theorem Primitive.common (p : Primitive V W d x n)
    (hφ : ∀ y, φ (MvPolynomial.C y) = ρ y)
    (h : Presents φ D P Q V W r)
    (hv : ¬Polynomial.X ∣ V) (ha : a=x+d+k) (hb : b+d=x+k)
    (hm : m=2*x+k) (hp : m ≤ n) (hr : m ≤ r) (hk : 0 < k)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) :
    Nonempty (Common φ ρ e D P Q p.A p.B) := by
  obtain ⟨c,hc,H⟩ := p.multiplier hv ha hb hm hp hk e
  let g := ∏ i : Fin m, (φ D)^i.val
  have hg : g ≠ 0 := prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ h.unit
  refine ⟨⟨hφ,h.unit,by have := p.capA;omega,by have := p.capB;omega,
    g*c,mul_ne_zero hg hc,fun N => ?_⟩⟩
  have hmap : (N.map (MvPolynomial.C (σ:=σ))).map φ = N.map ρ :=
    Matrix.ext fun i j => hφ _
  rw [h.stack_det hr,hmap,H,←mul_assoc]
end Dew71
end
end

/- AtlasDewLive71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 50000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Matrix Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {E F σ : Type} [Field E] [Field F]
  {f : Family} {b : f.Basis} {z : K} {ι : K →+* E} {u : E}
  {ρ : E →+* F} {s : Finset I} {g : Duo P1.node f.r s (94582+2*f.gap)}
  {D : MvPolynomial σ E} {V W : Polynomial (MvPolynomial σ E)}
  {j : σ → E} {A B : Polynomial F} {n t y a k m : ℕ}
theorem basic_order {D : MvPolynomial σ E} {V W : Polynomial (MvPolynomial σ E)}
    {H L M : Polynomial E} {j : σ → E} {n y d δ : ℕ}
    (h : Presents (MvPolynomial.eval j) D V W (H*L) (H*M) n)
    (hn : 2*y ≤ n) (hd : d ≤ δ) (hy : δ ≤ y)
    (hs : Short L M (y+d) (y-d) (y+δ)) :
    (Dew71.square V W (y+d) (y-d)).det ∈ thick j (y-δ) := by
  exact Trace.square_order h (by omega) hs (by omega)
namespace Family.Basis
def Sample (b : f.Basis) (ι : K →+* E) (u : E) (D : MvPolynomial σ E)
    (V W : Polynomial (MvPolynomial σ E)) (n : ℕ) (z : K) (j : σ → E) : Prop :=
  Presents (MvPolynomial.eval j) D V W
    (translate ι u (b.P-f.g z*b.Q)) (translate ι u (b.R-f.g z*b.S)) n
theorem Sample.present (h : b.Sample ι u D V W n z j) (l : b.Locator z) :
    Presents (MvPolynomial.eval j) D V W
      (translate ι u (f.hitLoc z)*translate ι u l.M)
      (translate ι u (f.hitLoc z)*translate ι u (-l.L)) n := by
  rw [←translate_mul,←translate_mul,←l.splitL,←l.splitR]
  exact h
theorem Locator.short (l : b.Locator z) (ι : K →+* E) (u : E) (hy : b.d ≤ y) :
    Short (translate ι u l.M) (translate ι u (-l.L)) (y+b.d) (y-b.d) (y+f.gap) := by
  constructor
  · rw [translate_degree]
    have := l.heightM
    omega
  rw [translate_degree,natDegree_neg]
  have := l.heightL
  omega
theorem Sample.square (h : b.Sample ι u D V W n z j) (hz : z ∈ f.labels)
    {δ : ℕ} (hδ : f.gap=δ) (hy : δ ≤ y) (hn : 2*y ≤ n) :
    (Dew71.square V W (y+b.d) (y-b.d)).det ∈ thick j (y-δ) := by
  let l : b.Locator z := Classical.choice (b.exists_locator hz)
  have hb : b.d ≤ δ := b.range.trans_eq hδ
  have hd := hb.trans hy
  have hs := l.short ι u hd
  rw [hδ] at hs
  exact basic_order (Sample.present h l) hn hb hy hs
end Family.Basis
end Dew71
end
end

/- AtlasDewGeneric71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {E F σ : Type} [Field E] [Field F] {f : Family} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t y x : ℕ}
theorem moving_first {P Q : Polynomial E} (h : ∀ c, v ≠ ρ c)
    (hp : eval 0 Q = 0 → eval 0 P ≠ 0)
    (hv : eval 0 V = eval 0 (P.map ρ)-v*eval 0 (Q.map ρ)) :
    ¬ Polynomial.X ∣ V := by
  intro hd
  obtain ⟨G,hG⟩ := hd
  rw [hG,eval_mul,eval_X,zero_mul] at hv
  have h₀ (U : Polynomial E) : eval 0 (U.map ρ) = ρ (eval 0 U) := by
    simpa only [map_zero] using eval_map_apply (p:=U) ρ 0
  rw [h₀,h₀] at hv
  by_cases hq : eval 0 Q = 0
  · rw [hq,map_zero,mul_zero,sub_zero] at hv
    exact (map_ne_zero_iff ρ ρ.injective).mpr (hp hq) hv.symm
  apply h (eval 0 P/eval 0 Q)
  rw [map_div₀,eq_div_iff ((map_ne_zero_iff ρ ρ.injective).mpr hq)]
  exact (sub_eq_zero.mp hv.symm).symm
structure Generic (b : f.Basis) (ι : K →+* E) (u : E)
    (φ : MvPolynomial σ E →+* F) (ρ : E →+* F)
    (D : MvPolynomial σ E) (P Q : Polynomial (MvPolynomial σ E))
    (V W : Polynomial F) (v : F) (n : ℕ) : Prop where
  coeff : ∀ y, φ (MvPolynomial.C y) = ρ y
  fresh : ∀ i, nodeAt ι u i ≠ 0
  moving : ∀ c, v ≠ ρ c
  presents : Presents φ D P Q V W n
  left : eval 0 V = eval 0 ((b.shift ι u).P.map ρ) - v*eval 0 ((b.shift ι u).Q.map ρ)
  right : eval 0 W = eval 0 ((b.shift ι u).R.map ρ) - v*eval 0 ((b.shift ι u).S.map ρ)
namespace Generic
variable (h : Generic b ι u φ ρ D P Q V W v n)
include h in
theorem liveL : ¬ Polynomial.X ∣ V := by
  refine moving_first h.moving ?_ h.left
  intro hq hp
  have H := (b.shift ι u).unit_at_zero h.fresh
  apply H
  rw [hp,hq,zero_mul,zero_mul,sub_zero]
include h in
theorem liveR : ¬ Polynomial.X ∣ W := by
  refine moving_first h.moving ?_ h.right
  intro hs hr
  have H := (b.shift ι u).unit_at_zero h.fresh
  apply H
  rw [hs,hr,mul_zero,mul_zero,sub_zero]
end Generic
end Dew71
end
end

/- AtlasDewFeed71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {E F σ : Type} [Field E] [Field F] {f : Family} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F}
  {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E}
  {φ : MvPolynomial σ E →+* F} {n c : ℕ} {w : σ → ℕ}
def defect (D : MvPolynomial σ E) (G : ℕ → MvPolynomial σ E) (n : ℕ) (P Q : Polynomial E) :=
  ofFn n fun i => D^i.val * MvPolynomial.C (P.coeff i) -
    ∑ j ∈ antidiagonal i.val, (D^j.1 * MvPolynomial.C (Q.coeff j.1)) * G j.2
theorem defect_cap (hD : WeightCap w c D)
    (hG : ∀ i < n, WeightCap w (i*c+c) (G i)) (P Q : Polynomial E)
    (i : ℕ) (hi : i < n) :
    WeightCap w (i*c+c) ((defect D G n P Q).coeff i) := by
  rw [defect,ofFn_coeff_eq_val_of_lt _ hi]
  refine (WeightCap.mono ((hD.pow i).mul (WeightCap.const _)) (by omega)).sub ?_
  refine WeightCap.sum fun j hj => ?_
  have he : j.1+j.2=i := mem_antidiagonal.mp hj
  have h := ((hD.pow j.1).mul (WeightCap.const (Q.coeff j.1))).mul (hG j.2 (by omega))
  exact h.mono (by rw [add_zero,←add_assoc,←add_mul,he])
theorem defect_eval (hφ : ∀ c, φ (MvPolynomial.C c) = ρ c)
    {A : Polynomial F} (hG : ∀ i < n, φ (G i) = (φ D)^i * A.coeff i)
    (P Q : Polynomial E) (i : ℕ) (hi : i < n) :
    φ ((defect D G n P Q).coeff i) =
      (φ D)^i * (P.map ρ - Q.map ρ*A).coeff i := by
  rw [defect,ofFn_coeff_eq_val_of_lt _ hi,map_sub,map_mul,map_pow,hφ,coeff_sub,
    coeff_map,map_sum,coeff_mul,mul_sub,mul_sum]
  apply congrArg ((φ D)^i*ρ (P.coeff i) - ·)
  refine sum_congr rfl fun j hj => ?_
  have he : j.1+j.2=i := mem_antidiagonal.mp hj
  rw [map_mul,map_mul,map_pow,hφ,hG j.2 (by omega),coeff_map,← he,pow_add]
  ring
namespace Family.Basis
def sourceL (b : f.Basis) (ι : K →+* E) (u : E)
    (D : MvPolynomial σ E) (G : ℕ → MvPolynomial σ E) (n : ℕ) :=
  defect D G n (translate ι u b.P) (translate ι u b.Q)
def sourceR (b : f.Basis) (ι : K →+* E) (u : E)
    (D : MvPolynomial σ E) (G : ℕ → MvPolynomial σ E) (n : ℕ) :=
  defect D G n (translate ι u b.R) (translate ι u b.S)
theorem source_budget (b : f.Basis) (ι : K →+* E) (u : E)
    (hD : WeightCap w c D) (hG : ∀ i < n, WeightCap w (i*c+c) (G i)) :
    Budget w c c n (b.sourceL ι u D G n) (b.sourceR ι u D G n) :=
  ⟨defect_cap hD hG _ _,defect_cap hD hG _ _⟩
theorem source_sample (b : f.Basis) (ι : K →+* E) (u : E) (z : K) {j : σ → E}
    (hD : MvPolynomial.eval j D ≠ 0)
    (hG : ∀ i < n, MvPolynomial.eval j (G i) =
      (MvPolynomial.eval j D)^i * (translate ι u (f.g z)).coeff i) :
    b.Sample ι u D (b.sourceL ι u D G n) (b.sourceR ι u D G n) n z j := by
  have H (P Q : Polynomial K) (i : ℕ) (hi : i < n) :
      MvPolynomial.eval j ((defect D G n (translate ι u P) (translate ι u Q)).coeff i) =
      (MvPolynomial.eval j D)^i * (translate ι u (P-f.g z*Q)).coeff i := by
    have hh := defect_eval (ρ:=RingHom.id E) (φ:=MvPolynomial.eval j) (fun c => MvPolynomial.eval_C c) hG
      (translate ι u P) (translate ι u Q) i hi
    rw [Polynomial.map_id,Polynomial.map_id,mul_comm (translate ι u Q),
      ←translate_mul,←translate_sub] at hh
    exact hh
  exact ⟨hD,H _ _,H _ _⟩
end Family.Basis
end Dew71
end
end

/- AtlasDewUnwind71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {E F σ τ : Type} [Field E] [Field F] [Finite τ]
  {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {ρ : E →+* F}
  {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E}
  {φ : MvPolynomial σ E →+* F} {n c l : ℕ} {w : σ → ℕ}
def unwind (φ : MvPolynomial σ E →+* F) (D : MvPolynomial σ E)
    (G : ℕ → MvPolynomial σ E) (n : ℕ) :=
  ofFn n fun i => φ (G i)/(φ D)^i.val
theorem unwind_coeff (hD : φ D ≠ 0) (G : ℕ → MvPolynomial σ E)
    (i : ℕ) (hi : i < n) :
    φ (G i) = (φ D)^i * (unwind φ D G n).coeff i := by
  rw [unwind,ofFn_coeff_eq_val_of_lt _ hi,mul_div_cancel₀ _ (pow_ne_zero _ hD)]
theorem unwind_value (φ : MvPolynomial σ E →+* F) (D : MvPolynomial σ E)
    (G : ℕ → MvPolynomial σ E) (hn : 0 < n) :
    eval 0 (unwind φ D G n) = φ (G 0) := by
  rw [←coeff_zero_eq_eval_zero,unwind,ofFn_coeff_eq_val_of_lt _ hn]
  simp
namespace Family.Basis
theorem source_generic (b : f.Basis) (ι : K →+* E) (u : E)
    (hf : ∀ i, nodeAt ι u i ≠ 0)
    (hφ : ∀ c, φ (MvPolynomial.C c) = ρ c)
    (hD : φ D ≠ 0) (hm : ∀ c, φ (G 0) ≠ ρ c) (hn : 0 < n) :
    Generic b ι u φ ρ D (b.sourceL ι u D G n) (b.sourceR ι u D G n)
      ((translate ι u b.P).map ρ - (translate ι u b.Q).map ρ * unwind φ D G n)
      ((translate ι u b.R).map ρ - (translate ι u b.S).map ρ * unwind φ D G n)
      (φ (G 0)) n := by
  refine ⟨hφ,hf,hm,⟨hD,defect_eval hφ (unwind_coeff hD G) _ _,
    defect_eval hφ (unwind_coeff hD G) _ _⟩,?_,?_⟩
  · rw [eval_sub,eval_mul,unwind_value φ D G hn,mul_comm _ (φ (G 0))]
    rfl
  rw [eval_sub,eval_mul,unwind_value φ D G hn,mul_comm _ (φ (G 0))]
  rfl
end Family.Basis
end Dew71
end
end

/- AtlasDewLift71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {E F σ τ : Type} [Field E] [Field F]
  {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {ρ : E →+* F}
  {D : MvPolynomial σ E} {G : ℕ → MvPolynomial σ E}
  {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {n c l : ℕ} {w : σ → ℕ}
structure Embedding (E σ τ : Type) [Field E] where
  tile : MvPolynomial τ E →ₐ[E] MvPolynomial σ E
  slot : σ → τ
  unit : ∀ i, tile (MvPolynomial.X (slot i)) = MvPolynomial.X i
namespace Embedding
variable (B : Embedding E σ τ)
def image (x : σ → E) (i : τ) := eval x (B.tile (MvPolynomial.X i))
def pull (P : Ideal (MvPolynomial σ E)) := Ideal.comap B.tile P
theorem value (x : σ → E) (i : σ) : B.image x (B.slot i) = x i := by
  rw [image,B.unit,eval_X]
theorem image_inj : Function.Injective B.image := by
  intro x y h
  funext i
  exact (B.value x i).symm.trans ((congrFun h (B.slot i)).trans (B.value y i))
theorem eval_image (x : σ → E) (R : MvPolynomial τ E) :
    eval (B.image x) R = eval x (B.tile R) := by
  have he : (aeval (B.image x) : MvPolynomial τ E →ₐ[E] E) =
      (aeval x).comp B.tile := by
    ext i
    rw [aeval_X,AlgHom.comp_apply,aeval_eq_eval]
    rfl
  simpa only [aeval_eq_eval,AlgHom.comp_apply] using DFunLike.congr_fun he R
theorem retract (R : MvPolynomial σ E) :
    B.tile (aeval (fun i => MvPolynomial.X (B.slot i)) R) = R := by
  have h : B.tile.comp (aeval fun i => MvPolynomial.X (B.slot i)) =
      AlgHom.id E (MvPolynomial σ E) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X,B.unit,AlgHom.id_apply]
  exact DFunLike.congr_fun h R
theorem surjective : Function.Surjective B.tile := fun R => ⟨_,B.retract R⟩
def lifts (R : MvPolynomial σ E) (r : ℕ) : Prop :=
  ∃ L : MvPolynomial τ E, L.totalDegree ≤ r ∧ B.tile L = R
end Embedding
end Dew71
end
end

/- AtlasDewBox71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable {E σ : Type} [Field E] [Fintype σ] {n a b c l : ℕ}
def inside (S T : σ → ℕ) (a b n : ℕ) (x : σ →₀ ℕ) :=
  Finsupp.weight S x ≤ a*n ∧ Finsupp.weight T x ≤ b*n
structure Box (σ : Type) where
  S : σ → ℕ
  T : σ → ℕ
  a : ℕ
  b : ℕ
  positive : ∀ i, 1 ≤ S i
  first : ∀ i, S i ≤ a
  second : ∀ i, T i ≤ b
  split : ∀ {n x}, inside S T a b (n+1) x →
    ∃ u v, x=u+v ∧ inside S T a b n u ∧ inside S T a b 1 v
namespace Box
variable (p : Box σ)
def mem (n : ℕ) := inside p.S p.T p.a p.b n
abbrev Exps (n : ℕ) := {x : σ →₀ ℕ // p.mem n x}
theorem degree {x : σ →₀ ℕ} (hx : p.mem n x) : x.degree ≤ p.a*n := by
  rw [Finsupp.degree_eq_weight_one]
  refine le_trans ?_ hx.1
  rw [Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (p.positive i)
instance (p : Box σ) (n : ℕ) : Fintype (p.Exps n) := by
  let f : p.Exps n → ↥(Finsupp.degreeLEFinset σ (p.a*n)) :=
    fun x => ⟨x.val,Finsupp.mem_degreeLEFinset.mpr (p.degree x.property)⟩
  exact Fintype.ofInjective f (fun _ _ h => Subtype.ext (congrArg (fun y => (y.1 : σ →₀ ℕ)) h))
def single (i : σ) : p.Exps 1 :=
  ⟨Finsupp.single i 1,by
    rw [mem,inside,Finsupp.weight_single,Finsupp.weight_single,one_smul,one_smul,mul_one,mul_one]
    exact ⟨p.first _,p.second _⟩⟩
def chart (E : Type) [Field E] : Embedding E σ (p.Exps 1) where
  tile := aeval (fun a => monomial a.val 1)
  slot := p.single
  unit := by
    intro i
    rw [aeval_X]
    rfl
theorem tile_var (i : p.Exps 1) : (p.chart E).tile (MvPolynomial.X i) = monomial i.val 1 :=
  by simp [chart]
theorem tile_monomial {x : σ →₀ ℕ} (hx : p.mem n x) (c : E) :
    (p.chart E).lifts (monomial x c) n := by
  induction n generalizing x with
  | zero =>
    have he : x=0 := (Finsupp.degree_eq_zero_iff _).mp
      (Nat.eq_zero_of_le_zero (by simpa using p.degree hx))
    subst x
    exact ⟨C c,by simp,by rw [monomial_zero'];exact (p.chart E).tile.commutes _⟩
  | succ n ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := p.split hx
    obtain ⟨Q,hQ,e⟩ := ih hu
    refine ⟨Q*MvPolynomial.X ⟨v,hv⟩,(totalDegree_mul _ _).trans
      (Nat.add_le_add hQ (totalDegree_X _).le),?_⟩
    rw [map_mul,p.tile_var,e,monomial_mul_monomial,mul_one]
theorem lift {R : MvPolynomial σ E} (hS : WeightCap p.S (p.a*n) R)
    (hT : WeightCap p.T (p.b*n) R) :
    (p.chart E).lifts R n := by
  choose Q hQ e using fun x : ↥R.support => p.tile_monomial (n:=n) (x:=x.val)
    ⟨hS x.val x.property,hT x.val x.property⟩ (R.coeff x.val)
  refine ⟨∑ x, Q x,totalDegree_finsetSum_le fun i _ => hQ i,?_⟩
  rw [map_sum]
  simp_rw [e]
  exact (sum_attach R.support (fun x => monomial x (R.coeff x))).trans (as_sum R).symm
theorem power {R : MvPolynomial σ E} (hS : WeightCap p.S (n*a) R)
    (hT : WeightCap p.T (n*b) R) (ha : l*a ≤ p.a) (hb : l*b ≤ p.b) :
    (p.chart E).lifts (R^l) n := by
  exact p.lift ((hS.pow l).mono (by rw [mul_left_comm, mul_comm n];exact Nat.mul_le_mul_right _ ha))
    ((hT.pow l).mono (by rw [mul_left_comm,mul_comm n];exact Nat.mul_le_mul_right _ hb))
end Box
end Dew71
end
end

/- AtlasDewMotion71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable {E σ : Type} [Field E] [Fintype σ] {d : Derivation ℤ E E}
  {w : σ → ℕ} {n c : ℕ} {P : MvPolynomial σ E}
structure Motion (E σ : Type) [Field E] where
  D : MvPolynomial σ E
  R : MvPolynomial σ E
  v : σ → MvPolynomial σ E
  value : σ
namespace Motion
variable (m : Motion E σ)
def step (d : Derivation ℤ E E) (i : ℕ) (P : MvPolynomial σ E) :=
  C (i+1:E)⁻¹ * (dr d m.D m.v P - C (i:E)*(m.R*P))
def flow (d : Derivation ℤ E E) : ℕ → MvPolynomial σ E
  | 0 => MvPolynomial.X m.value
  | i+1 => m.step d i (flow d i)
structure Small (m : Motion E σ) (w : σ → ℕ) (c : ℕ) : Prop where
  denom : WeightCap w c m.D
  rate : WeightCap w c m.R
  velocity : ∀ i, WeightCap w (w i+c) (m.v i)
  start : w m.value ≤ c
theorem Small.flow {m : Motion E σ} (h : m.Small w c) (d : Derivation ℤ E E) (i : ℕ) :
    WeightCap w (i*c+c) (m.flow d i) := by
  induction i with
  | zero =>
    rw [Motion.flow,zero_mul,zero_add]
    exact (WeightCap.var _).mono h.start
  | succ i ih =>
    rw [Motion.flow,step,Nat.succ_mul]
    apply WeightCap.scal
    refine (dr_cap d _ _ h.denom h.velocity ih).sub ?_
    rw [mul_comm m.R]
    exact (ih.mul h.rate).scal _
structure Regular (m : Motion E σ) (d : Derivation ℤ E E) (x : σ → E) : Prop where
  unit : eval x m.D ≠ 0
  rate : eval x m.R = d (eval x m.D)
  velocity : ∀ i, eval x (m.v i) = eval x m.D*d (x i)
theorem Regular.run {m : Motion E σ} {x : σ → E} (h : m.Regular d x)
    (q : ℕ → E) (h0 : x m.value = q 0)
    (hq : ∀ i, d (q i) = (i+1:E)*q (i+1))
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (i : ℕ) (hi : i < n) :
    eval x (m.flow d i) = (eval x m.D)^i * q i := by
  induction i with
  | zero => rw [flow,eval_X,h0,pow_zero,one_mul]
  | succ i ih =>
    rw [flow,step,eval_mul,eval_C,eval_sub,dr_eval _ _ _ _ h.velocity,eval_mul,eval_C,
      eval_mul,h.rate,ih (by omega),←mul_assoc (i:E)]
    exact advance d _ _ _ i (hc i hi) (hq i)
variable {f : Family} {ι : K →+* E} {u : E} {j : K → σ → E}
  {T : Finset K} {B : Box σ} {a l : ℕ}
theorem sample_stream (h : ∀ z ∈ T, m.Regular d (j z))
    (h₀ : ∀ z ∈ T, j z m.value = (translate ι u (f.g z)).coeff 0)
    (hd : ∀ c, d (ι c) = 0) (hu : d u = 1)
    (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (z : K) (hz : z ∈ T) (i : ℕ) (hi : i < n) :
    eval (j z) (m.flow d i) =
      (eval (j z) m.D)^i * (translate ι u (f.g z)).coeff i :=
  (h z hz).run (fun i => (translate ι u (f.g z)).coeff i)
    (h₀ z hz) (translated_derivative hd hu (f.g z)) hc i hi
end Motion
end Dew71
end
end

/- AtlasDewImplicit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable {E σ : Type} [Field E] [Fintype σ] {w : σ → ℕ} {n t c : ℕ}
  {Q : MvPolynomial σ E} {x : σ → E} {i : σ}
namespace Implicit
variable (d : Derivation ℤ E E) (nextJet : σ → MvPolynomial σ E)
  (Q : MvPolynomial σ E) (i : σ)
def W (j : σ) :=
  pderiv i Q * nextJet j - if j = i then dr d 1 nextJet Q else 0
def delta := dr d (pderiv i Q) (W d nextJet Q i)
def motion (head : σ) : Motion E σ where
  D := pderiv i Q * pderiv i Q
  R := delta d nextJet Q i (pderiv i Q) + delta d nextJet Q i (pderiv i Q)
  v := fun j => pderiv i Q * W d nextJet Q i j
  value := head
theorem delta_formula (P : MvPolynomial σ E) :
    delta d nextJet Q i P = pderiv i Q * dr d 1 nextJet P - dr d 1 nextJet Q * pderiv i P := by
  rw [delta,dr_apply,dr_apply d 1 nextJet P,one_mul,mul_add,mul_sum]
  simp only [W,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',
    mem_univ,if_true,mul_assoc]
  ring
theorem delta_Q : delta d nextJet Q i Q = 0 := by
  rw [delta_formula,mul_comm,sub_self]
theorem weight_W (hY : ∀ j, WeightCap w (w j+t) (nextJet j))
    (hQ : WeightCap w n Q) (j : σ) :
    WeightCap w (w j+(n-w i+t)) (W d nextJet Q i j) := by
  apply WeightCap.sub ((hQ.pd i |>.mul (hY j)).mono (by omega))
  split
  · subst j
    exact (dr_cap d _ _ (WeightCap.one.mono (Nat.zero_le _)) hY hQ).mono (by omega)
  exact WeightCap.zero
theorem weight_delta (hY : ∀ j, WeightCap w (w j+t) (nextJet j))
    (hQ : WeightCap w n Q) {P : MvPolynomial σ E} (hP : WeightCap w c P) :
    WeightCap w (c+(n-w i+t)) (delta d nextJet Q i P) :=
  dr_cap d _ _ ((hQ.pd i).mono (by omega)) (weight_W d nextJet Q i hY hQ) hP
theorem small (head : σ) (hY : ∀ j, WeightCap w (w j+t) (nextJet j))
    (hQ : WeightCap w n Q) (hh : w head ≤ c) (hc : 2*(n-w i)+t ≤ c) :
    (motion d nextJet Q i head).Small w c := by
  have h := hQ.pd i
  have hk := (weight_delta d nextJet Q i hY hQ h).mono (show _ ≤ c by omega)
  exact ⟨(h.mul h).mono (by omega),hk.add hk,fun j =>
    (h.mul (weight_W d nextJet Q i hY hQ j)).mono (by omega),hh⟩
theorem correction (x : σ → E) (hY : ∀ j, j ≠ i → eval x (nextJet j) = d (x j))
    (hQ : eval x Q = 0) :
    eval x (dr d 1 nextJet Q) = (eval x (nextJet i)-d (x i))*eval x (pderiv i Q) := by
  let V : σ → MvPolynomial σ E :=
    fun j => nextJet j - if j=i then C (eval x (nextJet i)-d (x i)) else 0
  have hh (j : σ) : eval x (V j) = eval x (1: MvPolynomial σ E)*d (x j) := by
    by_cases e : j=i
    · simp [V,e]
    simp [V,e,hY j e]
  have h := dr_eval d _ _ x hh Q
  rw [hQ,map_zero,mul_zero,dr_apply] at h
  simp only [V,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,if_true] at h
  rw [dr_apply]
  rw [←add_sub_assoc,map_sub,eval_mul,eval_C] at h
  exact sub_eq_zero.mp h
theorem regular (head : σ) (x : σ → E)
    (hY : ∀ j, j ≠ i → eval x (nextJet j) = d (x j))
    (hQ : eval x Q = 0) (hu : eval x (pderiv i Q) ≠ 0) :
    (motion d nextJet Q i head).Regular d x := by
  have hW (j : σ) : eval x (W d nextJet Q i j) = eval x (pderiv i Q)*d (x j) := by
    by_cases e : j=i
    · subst j
      rw [W,if_pos rfl,eval_sub,eval_mul,correction d nextJet Q i x hY hQ]
      ring
    rw [W,if_neg e,sub_zero,eval_mul,hY j e]
  refine ⟨?_,?_,?_⟩
  · simpa only [motion,eval_mul] using mul_ne_zero hu hu
  · simp only [motion,delta,eval_add,dr_eval d _ _ x hW,eval_mul,Derivation.leibniz,smul_eq_mul]
  intro j
  simp only [motion,eval_mul,hW,mul_assoc]
end Implicit
end Dew71
end
end

/- AtlasDewTrim71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
local notation "Coord" => Fin 3
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n t c : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i j : Coord}
def active (Q : MvPolynomial Coord E) (i : Coord) : Prop :=
  ∀ j ∈ Q.vars, j ≤ i
def mask (i j : Coord) := if j ≤ i then 0 else 1
def freeze (i : Coord) (x : Coord → E) (j : Coord) := if j ≤ i then x j else 0
def after (i j : Coord) : MvPolynomial Coord E :=
  if h : j < i then MvPolynomial.X ⟨j.val+1,by omega⟩ else 0
theorem kept_iff : WeightCap (mask i) 0 Q ↔ active Q i := by
  constructor
  · intro h j hj
    obtain ⟨a,ha,hj⟩ := coord_term hj
    obtain ⟨u,rfl⟩ := lower_term hj
    have hh := h _ ha
    rw [map_add,Finsupp.weight_single,one_smul,mask] at hh
    split at hh <;> omega
  intro h a ha
  rw [Finsupp.weight_eq_sum]
  have he (j : Coord) : a j • mask i j = 0 := by
    by_cases hj : a j = 0
    · simp [hj]
    have h' := h _ ((mem_vars_iff_mem_support j).mpr ⟨a,ha,Finsupp.mem_support_iff.mpr hj⟩)
    simp [mask,h']
  exact (sum_eq_zero fun j _ => he j).le
theorem kept_value (h : WeightCap (mask i) 0 Q) (x : Coord → E) :
    eval (freeze i x) Q = eval x Q := by
  apply hom_congr_vars _ _ rfl
  · ext a;simp
  intro j hj _
  rw [eval_X,eval_X,freeze,ite_eq_left (kept_iff.mp h j hj)]
theorem active_pd (h : active Q i) : active (pderiv j Q) i :=
  kept_iff.mp ((kept_iff.mpr h).pd j |>.mono (by omega))
theorem mask_after (i j : Coord) : WeightCap (mask i) (mask i j+0) (after i j : MvPolynomial Coord E) := by
  unfold after
  split
  · rename_i h
    exact (WeightCap.var _).mono (by
      simp only [mask,ite_eq_left (show (⟨j.val+1,by omega⟩ : Coord) ≤ i from h),Nat.zero_le])
  exact WeightCap.zero
theorem small_mask (h : active Q i) :
    (Implicit.motion d (after i) Q i 0).Small (mask i) 0 :=
  Implicit.small _ _ _ _ _ (mask_after i) (kept_iff.mpr h) (by simp [mask]) (by simp)
theorem flow_value (h : active Q i) (d : Derivation ℤ E E) (x : Coord → E) (n : ℕ) :
    eval (freeze i x) ((Implicit.motion d (after i) Q i 0).flow d n) =
    eval x ((Implicit.motion d (after i) Q i 0).flow d n) :=
  kept_value (by simpa using (small_mask (d:=d) h).flow d n) x
def Aligned (d : Derivation ℤ E E) (x : Coord → E) (i : Coord) : Prop :=
  ∀ j : Coord, ∀ h : j < i, d (x j) = x ⟨j.val+1,by omega⟩
theorem Aligned.sub (h : Aligned d x i) (hj : j ≤ i) : Aligned d x j :=
  fun _ h' => h _ (h'.trans_le hj)
theorem Aligned.trimmed (h : Aligned d x i) (j : Coord) (hj : j ≠ i) :
    eval (freeze i x) (after i j) = d (freeze i x j) := by
  unfold after
  split
  · rename_i hj'
    rw [eval_X,freeze,freeze,ite_eq_left (show (⟨j.val+1,by omega⟩ : Coord) ≤ i from hj'),
      ite_eq_left hj'.le,h _ hj']
  rw [map_zero,freeze,ite_eq_right (by omega),map_zero]
theorem Aligned.regular (ha : Aligned d x i) (h : active Q i)
    (hQ : eval x Q = 0) (hA : eval x (pderiv i Q) ≠ 0) :
    (Implicit.motion d (after i) Q i 0).Regular d (freeze i x) :=
  Implicit.regular d _ _ _ _ _ ha.trimmed
    ((kept_value (kept_iff.mpr h) _).trans hQ)
    (by rwa [kept_value (kept_iff.mpr (active_pd h))])
end Dew71
end
end

/- AtlasDewLocal71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable {E σ J : Type} [Field E] [Finite σ] {x : σ → E} {n t L : ℕ}
  {P : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
theorem local_near (h : g ∈ P ⊔ thick x t) (n : ℕ) :
    localSize P x (n+t) ≤ localSize (P ⊔ Ideal.span {g}) x (n+t) + localSize P x n := by
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h
  have hv' : v ∈ P ⊔ Ideal.span {g} := by
    have hh := (P ⊔ Ideal.span {g}).sub_mem (Ideal.mem_sup_right
      (Ideal.mem_span_singleton_self g)) (Ideal.mem_sup_left hu)
    rwa [←he,add_sub_cancel_left,he] at hh
  have heq : P ⊔ Ideal.span {v} = P ⊔ Ideal.span {g} := by
    apply le_antisymm
    · exact sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv'))
    refine sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    rw [←he]
    exact Ideal.add_mem _ (Ideal.mem_sup_left hu) (Ideal.mem_sup_right
      (Ideal.mem_span_singleton_self v))
  rw [←heq]
  exact local_step P P v x n t Ideal.le_colon hv
theorem local_small (h : g ∈ P ⊔ thick x t) (hn : n < t) :
    localSize P x n = localSize (P ⊔ Ideal.span {g}) x n := by
  have hh : g ∈ P ⊔ thick x (n+1) := (sup_le_sup_left (thick_anti x hn) _) h
  have he : P ⊔ Ideal.span {g} ⊔ thick x (n+1) = P ⊔ thick x (n+1) := by
    rw [sup_right_comm]
    exact sup_eq_left.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hh))
  rw [localSize,localSize,he]
theorem local_product (h : g ∈ P ⊔ thick x t) (n : ℕ) :
    localSize P x n * t ≤ (n+t)*localSize (P ⊔ Ideal.span {g}) x n := by
  by_cases ht : t = 0
  · rw [ht,mul_zero]
    exact Nat.zero_le _
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < t
    · rw [local_small h hn,mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    have hu := ih (n-t) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hu
    have hw := hu.trans (Nat.mul_le_mul_left n
      (local_mono (P ⊔ Ideal.span {g}) x (Nat.sub_le _ _)))
    have hh := local_near h (n-t)
    rw [Nat.sub_add_cancel (by omega)] at hh
    apply (Nat.mul_le_mul_right t hh).trans
    rw [add_mul,add_mul,mul_comm _ t,add_comm]
    exact Nat.add_le_add_right hw _
theorem site_sum {T : Finset J} {u : J → σ → E} {ord : J → ℕ}
    (hu : Set.InjOn u (T : Set J)) (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (ord z))
    (hl : ∀ z ∈ T, ord z ≤ L) (n : ℕ) :
    (∑ z ∈ T, localSize P (u z) n * ord z) ≤
      (n+L) * volume (P ⊔ Ideal.span {g}) (T.image u) n := by
  rw [volume,sum_image hu,mul_sum]
  refine sum_le_sum fun z hz => ?_
  exact (local_product (hv z hz) n).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left (hl z hz) n))
theorem site_degree {T : Finset J} {u : J → σ → E} {ord : J → ℕ}
    (hu : Set.InjOn u (T : Set J)) (hp : P.IsPrime) (hd : dim P = 1)
    (hg : g ∉ P) (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (ord z))
    (hl : ∀ z ∈ T, ord z ≤ L) (n : ℕ) :
    (∑ z ∈ T, (localSize P (u z) n : ℚ)*ord z) ≤
      ((n:ℚ)+L)*g.totalDegree*(affineHilbertPolynomial P).leadingCoeff := by
  have h₁ : (∑ z ∈ T, (localSize P (u z) n : ℚ)*ord z) ≤
      ((n:ℚ)+L)*volume (P ⊔ Ideal.span {g}) (T.image u) n := by
    exact_mod_cast site_sum hu hv hl n
  obtain ⟨h₂,h₃⟩ := principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hp hg
    le_rfl
  rw [show (affineHilbertPolynomial P).natDegree = 1 from hd] at h₂ h₃
  have h₄ := volume_dim_zero _ (show dim (P ⊔ Ideal.span {g}) = 0 by exact Nat.eq_zero_of_le_zero h₂)
    (T.image u) n
  rw [mul_assoc]
  refine h₁.trans (mul_le_mul_of_nonneg_left (h₄.trans ?_) (by positivity))
  simpa [Polynomial.leadingCoeff,show (affineHilbertPolynomial P).natDegree = 1 from hd] using h₃
end Dew71
end
end

/- AtlasDewSum71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Filter Koala73.Geometry
open scoped Classical
variable {d t : ℕ} {V F : ℕ → ℕ} {q c : ℚ}
theorem top_difference (m : ℕ) (t c : ℚ) :
    (backwardDifference t (monomial (m+1) c)).coeff m = t*(m+1:ℕ)*c := by
  by_cases h : c = 0
  · simp [h,backwardDifference]
  have H := coeff_backwardDifference_natDegree_sub_one t (monomial (m+1) c)
  simpa only [natDegree_monomial_eq _ h,Nat.succ_sub_one,leadingCoeff_monomial] using H
theorem summation (t : ℚ) (ht : t ≠ 0) (d : ℕ)
    (P : ℚ[X]) (hp : P.natDegree ≤ d) :
    ∃ Q : ℚ[X], Q.natDegree ≤ d+1 ∧ backwardDifference t Q = P ∧
      Q.coeff (d+1) = P.coeff d / (t*(d+1:ℕ)) := by
  induction d using Nat.strong_induction_on generalizing P with
  | ind d ih =>
    let c := P.coeff d / (t*(d+1:ℕ))
    let M := monomial (d+1) c
    let R := P-backwardDifference t M
    have hm : M.natDegree ≤ d+1 := by unfold M; rw [natDegree_monomial];split <;> omega
    have hr : R.natDegree ≤ d :=
      (natDegree_sub_le ..).trans (max_le hp ((natDegree_backwardDifference_le ..).trans (by omega)))
    have hc : R.coeff d = 0 := by
      unfold R M c
      rw [coeff_sub,top_difference,mul_div_cancel₀ _ (mul_ne_zero ht (by positivity)),sub_self]
    by_cases hz : R = 0
    · refine ⟨M,hm,(sub_eq_zero.mp hz).symm,by simp [M,c]⟩
    have hh : R.natDegree < d := lt_of_le_of_ne hr fun e =>
      leadingCoeff_ne_zero.mpr hz (by rw [leadingCoeff,e,hc])
    obtain ⟨L,hL,he,_⟩ := ih (d-1) (by omega) R (by omega)
    refine ⟨M+L,natDegree_add_le_of_degree_le hm (by omega),?_,?_⟩
    · rw [backwardDifference,map_add,add_sub_add_comm,←backwardDifference,←backwardDifference,he]
      exact add_sub_cancel _ _
    rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : L.natDegree < d+1),add_zero]
    simp [M,c]
theorem accumulate (hv : ∀ n, V (n+t) ≤ F (n+t) + V n)
    (hf : Cap F (d-1) c) (ht : 0 < t) (hd : 0 < d)
    (he : c ≤ t * (d:ℚ) * q) : Cap V d q := by
  obtain ⟨Q,hq,hc,hf⟩ := hf
  obtain ⟨P,hp,hP,hP'⟩ := summation t (by positivity) (d-1) Q hq
  rw [Nat.sub_add_cancel hd] at hp hP'
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  let diff := fun n : ℕ => (V n : ℚ) - P.eval (n:ℚ)
  obtain ⟨M,hM⟩ := ((Set.finite_Iic (N+t)).image diff).bddAbove
  have hbd (n : ℕ) : diff n ≤ M := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases le_or_gt n (N+t) with hn|hn
      · exact hM (Set.mem_image_of_mem _ (Set.mem_Iic.mpr hn))
      have hvt : (V n:ℚ) ≤ F n + (V (n-t):ℚ) := by
        have a := hv (n-t)
        rw [Nat.sub_add_cancel (by omega : t ≤ n)] at a
        exact_mod_cast a
      have h₁ := hN n (by omega)
      have hh := ih (n-t) (by omega)
      rw [←hP,eval_backwardDifference,←Nat.cast_sub (by omega : t ≤ n)] at h₁
      unfold diff at hh ⊢
      linarith only [hvt,h₁,hh]
  refine ⟨P+C M,natDegree_add_le_of_degree_le hp (by simp),?_,?_⟩
  · rw [coeff_add,coeff_C_of_ne_zero hd.ne',add_zero,hP',div_le_iff₀ (by positivity),mul_comm q]
    exact hc.trans he
  filter_upwards with n
  rw [eval_add,eval_C,add_comm]
  exact sub_le_iff_le_add.mp (hbd n)
end Dew71
end
end

/- AtlasDewWeighted71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable {E σ J : Type} [Field E] [Finite σ]
  {P : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {F G : ℕ → ℕ}
theorem cap_mono (h : Cap F d c) (hg : ∀ n, G n ≤ F n) (hb : c ≤ b) : Cap G d b := by
  obtain ⟨Q,hq,hc,he⟩ := h
  refine ⟨Q,hq,hc.trans hb,?_⟩
  filter_upwards [he] with n hn
  exact (show (G n:ℚ) ≤ F n by exact_mod_cast hg n).trans hn
theorem cap_scale (h : Cap F d c) (l : ℕ) :
    Cap (fun n => l*F n) d (l*c) := by
  obtain ⟨Q,hq,hc,he⟩ := h
  refine ⟨Polynomial.C (l:ℚ) * Q,(Polynomial.natDegree_C_mul_le _ _).trans hq,?_,?_⟩
  · rw [Polynomial.coeff_C_mul]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  filter_upwards [he] with n hn
  rw [Polynomial.eval_mul,Polynomial.eval_C,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hn (by positivity)
theorem cap_cancel (h : Cap (fun n => l*F n) d c) (hl : 0 < l) (hb : c ≤ l*b) :
    Cap F d b := by
  obtain ⟨Q,hq,hc,he⟩ := h
  refine ⟨Polynomial.C (l:ℚ)⁻¹ * Q,(Polynomial.natDegree_C_mul_le _ _).trans hq,?_,?_⟩
  · rw [Polynomial.coeff_C_mul,inv_mul_le_iff₀ (by positivity)]
    exact hc.trans hb
  filter_upwards [he] with n hn
  rw [Polynomial.eval_mul,Polynomial.eval_C,le_inv_mul_iff₀ (by positivity)]
  rwa [Nat.cast_mul] at hn
def load (P : Ideal (MvPolynomial σ E)) (T : Finset J) (u : J → σ → E)
    (w : J → ℕ) (n : ℕ) := ∑ z ∈ T, w z * localSize P (u z) n
def band (P : Ideal (MvPolynomial σ E)) (T : Finset J) (u : J → σ → E)
    (w v : J → ℕ) (n : ℕ) :=
  ∑ z ∈ T, w z * ∑ i ∈ range (v z), localSize P (u z) (n+i)
omit [Finite σ] in
theorem load_one (h : Set.InjOn u (T : Set J)) :
    load P T u (fun _ => 1) = volume P (T.image u) := by
  funext n
  rw [load,volume,sum_image h]
  simp
omit [Finite σ] in
theorem load_scale (l : ℕ) :
    load P T u (fun z => l*w z) = fun n => l*load P T u w n := by
  funext n
  rw [load,load,mul_sum]
  simp only [mul_assoc]
omit [Finite σ] in
theorem load_mono (hw : ∀ z ∈ T, w z ≤ v z) (n : ℕ) : load P T u w n ≤ load P T u v n :=
  sum_le_sum fun z hz => Nat.mul_le_mul_right _ (hw z hz)
theorem load_subadd (g : MvPolynomial σ E) (n : ℕ) :
    load P T u w n ≤ load (P ⊔ Ideal.span {g}) T u w n + load (P.colon {g}) T u w n := by
  rw [load,load,load,←sum_add_distrib]
  apply sum_le_sum
  intro z _
  rw [←mul_add]
  exact Nat.mul_le_mul_left _ (by
    simpa [volume] using volume_subadd P g {u z} n)
theorem band_ge (n : ℕ) : load P T u (fun z => w z * v z) n ≤ band P T u w v n := by
  apply sum_le_sum
  intro z _
  rw [mul_assoc]
  apply Nat.mul_le_mul_left
  have he := sum_le_sum (s := range (v z)) (f := fun _ => localSize P (u z) n)
    (g := fun i => localSize P (u z) (n+i)) (fun i _ => local_mono P (u z) (by omega))
  simpa only [sum_const,card_range,smul_eq_mul] using he
theorem band_step (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (v z)) (hl : ∀ z ∈ T, v z ≤ l)
    (n : ℕ) : band P T u w v (n+1) ≤
      load (P ⊔ Ideal.span {g}) T u w (n+1+l) + band P T u w v n := by
  rw [band,load,band,←sum_add_distrib]
  apply sum_le_sum
  intro z hz
  rw [←mul_add]
  apply Nat.mul_le_mul_left
  have he := sum_range_succ' (fun i => localSize P (u z) (n+i)) (v z)
  rw [sum_range_succ] at he
  have heq : (fun i => localSize P (u z) (n+(i+1))) = (fun i => localSize P (u z) (n+1+i)) := by
    funext i
    rw [show n + (i+1) = n+1+i by omega]
  rw [heq] at he
  simp only [Nat.add_zero] at he
  have hi := local_near (hv z hz) n
  have ht := local_mono (P ⊔ Ideal.span {g}) (u z)
    (show n+v z ≤ n+1+l by have := hl z hz; omega)
  refine Nat.add_le_add_iff_right.mp (show _ + localSize P (u z) n ≤ _ from ?_)
  rw [← he]
  omega
theorem load_cut (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (v z))
    (hd : 0 < d) (h : Cap (load (P ⊔ Ideal.span {g}) T u w) (d-1) c)
    (hb : c ≤ d * b) : Cap (load P T u (fun z => w z * v z)) d b := by
  let l := T.sup v
  have hh : ∀ z ∈ T, v z ≤ l := fun z hz => le_sup hz
  have ha : Cap (band P T u w v) d b :=
    accumulate (t := 1) (F := fun n => load (P ⊔ Ideal.span {g}) T u w (n+l))
      (band_step hv hh) (h.shift l) (by decide) hd (by simpa using hb)
  exact cap_mono ha band_ge le_rfl
end Dew71
end
end

/- AtlasDewImage71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71.Embedding
open MvPolynomial Finset Koala73.Geometry Module
open scoped Classical
variable {E σ τ : Type} [Field E] (B : Embedding E σ τ)
def factor (P : Ideal (MvPolynomial σ E)) :
    MvPolynomial τ E ⧸ B.pull P →ₐ[E] MvPolynomial σ E ⧸ P :=
  Ideal.quotientMapₐ P B.tile le_rfl
theorem factor_mk (P : Ideal (MvPolynomial σ E)) (p : MvPolynomial τ E) :
    B.factor P (Ideal.Quotient.mk (B.pull P) p) = Ideal.Quotient.mk P (B.tile p) := rfl
theorem factor_bij (P : Ideal (MvPolynomial σ E)) : Function.Bijective (B.factor P) := by
  constructor
  · intro x y h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [B.factor_mk,B.factor_mk,Ideal.Quotient.eq] at h
    rw [Ideal.Quotient.eq,pull,Ideal.mem_comap,map_sub]
    exact h
  intro a
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y,rfl⟩ := B.surjective x
  exact ⟨_,B.factor_mk P y⟩
theorem dimension [Finite σ] [Finite τ] (P : Ideal (MvPolynomial σ E)) :
    dim (B.pull P) = dim P :=
  (natDegree_affineHilbertPolynomial_eq_of_finite_of_injective (B.factor P)
    (RingHom.Finite.of_surjective _ (B.factor_bij P).2) (B.factor_bij P).1).symm
theorem thick_map (x : σ → E) (n : ℕ) :
    thick (B.image x) n ≤ B.pull (thick x n) := by
  have h : (thick (B.image x) 1).map B.tile ≤ thick x 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro p hp
    change B.tile p ∈ thick x 1
    rw [thick_one,aeval_eq_eval,←B.eval_image,←aeval_eq_eval]
    exact thick_one.mp hp
  rw [pull,←Ideal.map_le_iff_le_comap,thick_eq_pow,thick_eq_pow x,Ideal.map_pow]
  exact Ideal.pow_right_mono h _
theorem pull_local (P : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :
    B.pull P ⊔ thick (B.image x) n = B.pull (P ⊔ thick x n) := by
  refine le_antisymm (sup_le (Ideal.comap_mono le_sup_left)
    ((B.thick_map x n).trans (Ideal.comap_mono le_sup_right))) ?_
  intro p hp
  change B.tile p ∈ P ⊔ thick x n at hp
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp hp
  let q : MvPolynomial τ E := aeval (fun i => MvPolynomial.X (B.slot i)) b
  have hq : q ∈ thick (B.image x) n :=
    mapped_thick (fun i => by rw [eval_X,B.value]) hb
  have hq' : p-q ∈ B.pull P := by
    change B.tile (p-q) ∈ P
    rw [map_sub,←he,show B.tile q = b from B.retract b,add_sub_cancel_right]
    exact ha
  exact Submodule.mem_sup.mpr ⟨_,hq',_,hq,sub_add_cancel _ _⟩
theorem local_eq (P : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :
    localSize (B.pull P) (B.image x) n = localSize P x n := by
  rw [localSize,localSize,B.pull_local]
  exact (LinearEquiv.ofBijective (B.factor (P ⊔ thick x (n+1))).toLinearMap
    (B.factor_bij _)).finrank_eq
theorem volume_eq (P : Ideal (MvPolynomial σ E)) (T : Finset (σ → E)) :
    volume (B.pull P) (T.image B.image) = volume P T := by
  funext n
  rw [volume,volume,sum_image B.image_inj.injOn]
  exact sum_congr rfl fun _ _ => B.local_eq _ _ _
end Dew71.Embedding
end
end

/- AtlasDewHilbert71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}
theorem around_degree (u : σ → E) (f : MvPolynomial σ E) :
    (around u f).totalDegree ≤ f.totalDegree := by
  letI := Fintype.ofFinite σ
  exact mapped_price (F := fun i => MvPolynomial.C (u i) + MvPolynomial.X i)
    (fun i => (totalDegree_add ..).trans (by simp)) (WeightCap.of_total le_rfl)
theorem local_hilbert (P : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :
    localSize P x n ≤ affineHilbertFunction P n := by
  let hP : P ≤ P ⊔ thick x (n+1) := le_sup_left
  let F := (Ideal.Quotient.factorₐ E hP).toLinearMap.domRestrict (quotientDegreeLE P n)
  suffices Function.Surjective F from LinearMap.finrank_le_finrank_of_surjective this
  intro a
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g,hg,he⟩ := low_part (around x f) n
  refine ⟨⟨Ideal.Quotient.mk P (around (-x) g),
    mk_mem_quotientDegreeLE ((around_degree _ _).trans hg)⟩,?_⟩
  symm
  change Ideal.Quotient.mk _ f = Ideal.Quotient.mk _ (around (-x) g)
  rw [Ideal.Quotient.eq]
  apply Ideal.mem_sup_right
  change around x (f - around (-x) g) ∈ idealOfVars σ E ^ (n+1)
  rwa [map_sub,around_around]
theorem load_hilbert (P : Ideal (MvPolynomial σ E)) (T : Finset J)
    (u : J → σ → E) (w : J → ℕ) :
    Cap (load P T u w) (dim P)
      ((∑ z ∈ T, w z:ℕ)*(affineHilbertPolynomial P).leadingCoeff) := by
  have h : Cap (affineHilbertFunction P) (dim P)
      (affineHilbertPolynomial P).leadingCoeff :=
    ⟨_,le_rfl,le_rfl,(eventually_eval_affineHilbertPolynomial P).mono fun _ h => h.ge⟩
  refine cap_mono (cap_scale h (∑ z ∈ T, w z)) (fun n => ?_) le_rfl
  rw [load,sum_mul]
  exact sum_le_sum fun z _ => Nat.mul_le_mul_left _ (local_hilbert P (u z) n)
theorem load_lower_dim (hd : dim P < d) :
    Cap (load P T u w) d 0 := cap_raise (load_hilbert ..) hd le_rfl
def coeff (B : Embedding E σ τ) (P : Ideal (MvPolynomial σ E)) (d : ℕ) : ℚ :=
  (affineHilbertPolynomial (B.pull P)).coeff d
theorem coeff_nonneg (hd : dim P ≤ d) : 0 ≤ coeff B P d :=
  hp_nonneg _ _ ((B.dimension P).trans_le hd)
theorem coeff_pos (hp : P ≠ ⊤) (hd : dim P = d) : 0 < coeff B P d := by
  have h : B.pull P ≠ ⊤ := by
    intro h
    have ht : (1 : MvPolynomial τ E) ∈ B.pull P := (Ideal.eq_top_iff_one _).mp h
    change B.tile 1 ∈ P at ht
    rw [map_one] at ht
    exact hp ((Ideal.eq_top_iff_one _).mpr ht)
  rw [coeff,← hd,←B.dimension P]
  exact leadingCoeff_affineHilbertPolynomial_pos h
theorem coeff_lower (hd : dim P < d) : coeff B P d = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((B.dimension P).trans_lt hd)
theorem Embedding.pull_span (B : Embedding E σ τ) (P : Ideal (MvPolynomial σ E))
    (g : MvPolynomial τ E) :
    B.pull (P ⊔ Ideal.span {B.tile g}) = B.pull P ⊔ Ideal.span {g} := by
  refine le_antisymm ?_ (sup_le (Ideal.comap_mono le_sup_left)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
  · intro p hp
    change B.tile p ∈ P ⊔ Ideal.span {B.tile g} at hp
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hp
    obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hv
    obtain ⟨a,rfl⟩ := B.surjective q
    have h : p-g*a ∈ B.pull P := by
      change B.tile (p-g*a) ∈ P
      rwa [map_sub,map_mul,←he,add_sub_cancel_right]
    exact Submodule.mem_sup.mpr
      ⟨_,h,_,Ideal.mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel _ _⟩
  exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
theorem Embedding.pull_colon (B : Embedding E σ τ) (P : Ideal (MvPolynomial σ E))
    (g : MvPolynomial τ E) :
    B.pull (P.colon {B.tile g}) = (B.pull P).colon {g} := by
  ext p
  rw [Submodule.mem_colon_singleton,smul_eq_mul,pull,pull,Ideal.mem_comap,Ideal.mem_comap,
    Submodule.mem_colon_singleton,smul_eq_mul,map_mul]
theorem coeff_step (hd : dim P ≤ d) (g : MvPolynomial σ E) :
    coeff B (P ⊔ Ideal.span {g}) d + coeff B (P.colon {g}) d ≤ coeff B P d := by
  obtain ⟨a,rfl⟩ := B.surjective g
  rw [coeff,coeff,B.pull_span,B.pull_colon]
  exact hp_step _ _ _ ((B.dimension P).trans_le hd)
end Dew71
end
end

/- AtlasDewPrime71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
variable {E σ τ J : Type} [Field E] [Finite σ] [Finite τ]
  {P I : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {T : Finset J} {u : J → σ → E} {w v : J → ℕ}
  {d l : ℕ} {c b : ℚ} {B : Embedding E σ τ}
def RateCap (B : Embedding E σ τ) (I : Ideal (MvPolynomial σ E))
    (T : Finset J) (u : J → σ → E) (w : J → ℕ) (d : ℕ) (b : ℚ) :=
  ∀ P : Ideal (MvPolynomial σ E), I ≤ P → P.IsPrime → dim P = d →
    Cap (load P T u w) d (b*coeff B P d)
theorem RateCap.restrict (h : RateCap B I T u w d b) (hi : I ≤ P) :
    RateCap B P T u w d b :=
  fun Q hq => h Q (hi.trans hq)
omit [Finite σ] in
theorem split_not_prime (hp : ¬ P.IsPrime) (ht : P ≠ ⊤) :
    ∃ g, P < P ⊔ Ideal.span {g} ∧ P < P.colon {g} := by
  have he : ∃ f g, f*g ∈ P ∧ f ∉ P ∧ g ∉ P := by
    by_contra! h
    exact hp ⟨ht,fun {f g} hm => or_iff_not_imp_left.mpr (h f g hm)⟩
  obtain ⟨f,g,hfg,hf,hg⟩ := he
  refine ⟨g,lt_of_le_not_ge le_sup_left ?_,lt_of_le_not_ge Ideal.le_colon ?_⟩
  · exact fun h => hg (h (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  exact fun h => hf (h (Submodule.mem_colon_singleton.mpr hfg))
theorem RateCap.all (h : RateCap B I T u w d b) (hb : 0 ≤ b) (hd : 0 < d) (hI : dim I ≤ d) :
    Cap (load I T u w) d (b*coeff B I d) := by
  induction I using WellFounded.induction (wellFounded_gt (α := Ideal (MvPolynomial σ E))) with
  | h I ih =>
    rcases hI.eq_or_lt with hI|hI
    · by_cases hp : I.IsPrime
      · exact h _ le_rfl hp hI
      have ht : I ≠ ⊤ := by
        rintro rfl
        simp [dim] at hI
        omega
      obtain ⟨g,ha,hc⟩ := split_not_prime hp ht
      have h₁ := ih _ ha (h.restrict ha.le) ((natDegree_affineHilbertPolynomial_le_of_le ha.le).trans_eq hI)
      have h₂ := ih _ hc (h.restrict hc.le) ((natDegree_affineHilbertPolynomial_le_of_le hc.le).trans_eq hI)
      refine Cap.plus (load_subadd g) h₁ h₂ ?_
      rw [←mul_add]
      exact mul_le_mul_of_nonneg_left (coeff_step hI.le g) hb
    rw [coeff_lower hI,mul_zero]
    exact load_lower_dim hI
theorem RateCap.bound (h : RateCap B I T u w d b) (hb : 0 ≤ b) (hd : 0 < d)
    (hP : I ≤ P) (hp : dim P ≤ d) (hc : b*coeff B P d ≤ c) :
    Cap (load P T u w) d c :=
  cap_mono ((h.restrict hP).all hb hd hp) (fun _ => le_rfl) hc
theorem cut_drop (hp : P.IsPrime) (hg : g ∉ P) :
    dim (P ⊔ Ideal.span {g}) ≤ dim P - 1 :=
  (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime hp hg le_rfl).1
theorem coeff_principal (hp : P.IsPrime) (hd : dim P = d) (hg : g ∉ P)
    (h : B.lifts g l) :
    coeff B (P ⊔ Ideal.span {g}) (d-1) ≤ l*(d:ℚ)*coeff B P d := by
  obtain ⟨a,ha,rfl⟩ := h
  have hp' : (B.pull P).IsPrime := Ideal.comap_isPrime _ _
  have hg' : a ∉ B.pull P := hg
  have hd' : dim (B.pull P) = d := (B.dimension P).trans hd
  have hc := (principalCut_natDegree_affineHilbertPolynomial_le_and_coeff_le_of_isPrime
    hp' hg' le_rfl).2
  change (affineHilbertPolynomial (B.pull P)).natDegree = d at hd'
  rw [hd',Polynomial.leadingCoeff,hd'] at hc
  rw [coeff,B.pull_span]
  refine hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
    (coeff_nonneg hd.le))
  exact_mod_cast ha
end Dew71
end
end
