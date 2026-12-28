import ProximityPrize.SubmissionLower.Frost085
set_option linter.all false
set_option Elab.async false

section AgMerge_Frost086
set_option autoImplicit false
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
  {ρ : E →+* F} {s : Finset I} {g : Duo P1.node f.r s (94562+2*f.gap)}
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
end AgMerge_Frost086

section AgMerge_Frost087
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewPower71 -/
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
omit [Finite σ] in
theorem colon_span_power (hp : P.IsPrime) (hg : g ∉ P) (n : ℕ) :
    (P ⊔ Ideal.span {g^(n+1)}).colon {g} = P ⊔ Ideal.span {g^n} := by
  ext f
  rw [Submodule.mem_colon_singleton,smul_eq_mul]
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hv
    have h : (f-g^n*a)*g ∈ P := by
      rw [sub_mul,←he,pow_succ,mul_right_comm (g^n) g a,add_sub_cancel_right]
      exact hu
    exact Submodule.mem_sup.mpr ⟨_,(hp.mem_or_mem h).resolve_right hg,
      _,Ideal.mem_span_singleton.mpr ⟨a,rfl⟩,sub_add_cancel _ _⟩
  intro h
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp hv
  rw [add_mul]
  exact Submodule.add_mem_sup (Ideal.mul_mem_right _ _ hu)
    (Ideal.mem_span_singleton.mpr ⟨a,by rw [pow_succ,mul_right_comm]⟩)
omit [Finite σ] in
theorem span_sup_power (P : Ideal (MvPolynomial σ E)) (g : MvPolynomial σ E) (n : ℕ) :
    P ⊔ Ideal.span {g^(n+1)} ⊔ Ideal.span {g} = P ⊔ Ideal.span {g} := by
  rw [sup_assoc,sup_eq_right.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    (Ideal.mem_span_singleton.mpr (dvd_pow_self g (by omega)))))]
theorem coeff_power (hp : P.IsPrime) (hd : dim P = d) (hg : g ∉ P) (n : ℕ) :
    n*coeff B (P ⊔ Ideal.span {g}) (d-1) ≤ coeff B (P ⊔ Ideal.span {g^n}) (d-1) := by
  have he (m : ℕ) : dim (P ⊔ Ideal.span {g^m}) ≤ d-1 :=
    (cut_drop hp (fun h => hg (hp.mem_of_pow_mem _ h))).trans_eq (by rw [hd])
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul]; exact coeff_nonneg (he _)
  | succ n ih =>
    have h := coeff_step (B:=B) (he (n+1)) g
    rw [colon_span_power hp hg,span_sup_power] at h
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (add_le_add_right ih _).trans h
def Allowed (B : Embedding E σ τ) (g : MvPolynomial σ E) (c : ℚ) :=
  ∃ n l : ℕ, 0 < n ∧ B.lifts (g^n) l ∧ (l:ℚ) ≤ n*c
theorem coeff_allowed (hp : P.IsPrime) (hd : dim P = d) (hg : g ∉ P)
    (h : Allowed B g c) :
    coeff B (P ⊔ Ideal.span {g}) (d-1) ≤ c*d*coeff B P d := by
  obtain ⟨n,l,hn,hl,h⟩ := h
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℚ) by positivity)
  have hk := coeff_principal hp hd (g:=g^n) (fun h => hg (hp.mem_of_pow_mem _ h)) hl
  rw [←mul_assoc,←mul_assoc]
  exact (coeff_power hp hd hg n).trans (hk.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
      (coeff_nonneg hd.le)))
theorem RateCap.cut (h : RateCap B I T u w (d-1) b) (hb : 0 ≤ b) (hd : 1 < d)
    (hP : I ≤ P) (hp : P.IsPrime) (he : dim P = d)
    (hg : g ∉ P) (hl : Allowed B g c)
    (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) (v z)) :
    Cap (load P T u (fun z => w z * v z)) d (b*c*coeff B P d) := by
  refine load_cut hv (by omega) (h.bound hb (by omega)
    (hP.trans le_sup_left) ((cut_drop hp hg).trans_eq (by rw [he])) le_rfl) ?_
  exact (mul_le_mul_of_nonneg_left (coeff_allowed hp he hg hl) hb).trans_eq (by ring)
end Dew71
end
end

/- AtlasDewIncident71 -/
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
def incident (P : Ideal (MvPolynomial σ E)) (T : Finset J) (u : J → σ → E) :=
  T.filter fun z => u z ∈ zeroLocus E P
omit [Finite σ] in
theorem mem_incident {z : J} :
    z ∈ incident P T u ↔ z ∈ T ∧ u z ∈ zeroLocus E P := mem_filter
omit [Finite σ] in
theorem incident_sub : incident P T u ⊆ T := filter_subset _ _
omit [Finite σ] in
theorem incident_eval {z : J} (h : z ∈ incident P T u) (hg : g ∈ P) :
    eval (u z) g = 0 := by
  rw [←aeval_eq_eval]
  exact (mem_incident.mp h).2 g hg
omit [Finite σ] in
theorem load_incident (P : Ideal (MvPolynomial σ E)) (T : Finset J)
    (u : J → σ → E) (w : J → ℕ) :
    load P (incident P T u) u w = load P T u w := by
  funext n
  apply sum_subset incident_sub
  intro z hz h
  rw [localSize_off _ _ n (fun h' => h (mem_incident.mpr ⟨hz,h'⟩)),mul_zero]
omit [Finite σ] in
theorem load_sub (S : Finset J) (h : S ⊆ T) :
    ∀ n, load P S u w n ≤ load P T u w n := fun _ => sum_le_sum_of_subset h
theorem RateCap.sub (h : RateCap B I T u w d b) {S : Finset J} (hs : S ⊆ T) :
    RateCap B I S u w d b := by
  intro P hi hp hd
  exact cap_mono (h P hi hp hd) (load_sub S hs) le_rfl
theorem RateCap.mono (h : RateCap B I T u w d b) (hb : b ≤ c) :
    RateCap B I T u w d c := by
  intro P hi hp hd
  exact cap_mono (h P hi hp hd) (fun _ => le_rfl)
    (mul_le_mul_of_nonneg_right hb (coeff_nonneg hd.le))
theorem load_upper (hd : dim P = d) (hb : (∑ z ∈ T, w z:ℕ) ≤ b) :
    Cap (load P T u w) d (b*coeff B P d) := by
  have h := load_hilbert (B.pull P) T (B.image ∘ u) w
  have h' : (affineHilbertPolynomial (B.pull P)).natDegree = d :=
    (B.dimension P).trans hd
  rw [B.dimension P,hd,Polynomial.leadingCoeff,h'] at h
  refine cap_mono h (fun n => ?_) (mul_le_mul_of_nonneg_right hb (coeff_nonneg hd.le))
  rw [load,load]
  simp only [Function.comp_apply,B.local_eq,le_refl]
theorem load_unit (hd : dim P = d) (hb : (T.card:ℚ) ≤ b) :
    Cap (load P T u (fun _ => 1)) d (b*coeff B P d) :=
  load_upper hd (by simpa using hb)
omit [Finite σ] in
theorem prime_map (hp : P.IsPrime) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial σ E →+* F), P = RingHom.ker φ := by
  let _ := hp
  let R := MvPolynomial σ E ⧸ P
  let F := FractionRing R
  let ρ := algebraMap R F
  refine ⟨F,inferInstance,ρ.comp (Ideal.Quotient.mk P),?_⟩
  ext g
  rw [RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff ρ (IsFractionRing.injective R F),
    Ideal.Quotient.eq_zero_iff_mem]
end Dew71
end
end

/- AtlasDewRich71 -/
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
theorem interpolate_thick (N n : ℕ)
    (h : load P T u (fun _ => 1) n < affineHilbertFunction (B.pull P) N) :
    ∃ g, g ∉ P ∧ B.lifts g N ∧ ∀ z ∈ T, g ∈ P ⊔ thick (u z) (n+1) := by
  let R := MvPolynomial σ E
  let A := quotientDegreeLE (B.pull P) N
  let U (z : T) := P ⊔ thick (u z.val) (n+1)
  have hu (z : T) : P ≤ U z := le_sup_left
  let F : A →ₗ[E] ((z : T) → R ⧸ U z) :=
    LinearMap.pi fun z => ((Ideal.Quotient.factorₐ E (hu z)).toLinearMap.comp
      (B.factor P).toLinearMap).domRestrict A
  let _ : ∀ z : T, Module.Finite E (R ⧸ U z) := fun z => thick_finite P (u z.val) n
  have hn : ¬ Function.Injective F := by
    intro hF
    have hb := LinearMap.finrank_le_finrank_of_injective hF
    rw [Module.finrank_pi_fintype] at hb
    rw [load,←sum_coe_sort] at h
    simp only [one_mul] at h
    exact h.not_ge hb
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨⟨x,hx⟩,he,hne⟩ := hn
  obtain ⟨p,hp,rfl⟩ := mem_quotientDegreeLE.mp hx
  refine ⟨B.tile p,?_,⟨p,hp,rfl⟩,?_⟩
  · intro hm
    exact hne (Subtype.ext ((Ideal.Quotient.eq_zero_iff_mem).mpr hm))
  intro z hz
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun he ⟨z,hz⟩)
omit [Finite σ] in
theorem lower_eventual {Q : Ideal (MvPolynomial τ E)} (hd : dim Q = d)
    (hc : c < (affineHilbertPolynomial Q).coeff d) :
    ∀ᶠ n : ℕ in atTop, c*(n:ℚ)^d < affineHilbertFunction Q n := by
  have hl : (Polynomial.monomial d c).natDegree ≤ d := Polynomial.natDegree_monomial_le c
  have hh : (Polynomial.monomial d c).coeff d < (affineHilbertPolynomial Q).coeff d := by
    simpa using hc
  filter_upwards [cap_lower hl hd.le hh,eventually_eval_affineHilbertPolynomial Q] with n hn he
  rwa [Polynomial.eval_monomial,he] at hn
theorem rich (h : Cap (load P T u (fun _ => 1)) d c)
    (hd : dim P = d) {a : ℕ} (ha : 0 < a) (hl : 0 < l)
    (hc : c*(l:ℚ)^d < coeff B P d*(a:ℚ)^d) :
    ∃ n : ℕ, 0 < n ∧ ∃ g, g ∉ P ∧ B.lifts g (a*n) ∧
      ∀ z ∈ T, g ∈ P ⊔ thick (u z) (l*n) := by
  have ha' : 0 < (a:ℚ)^d := by positivity
  have hl' : 0 < (l:ℚ)^d := by positivity
  obtain ⟨x,hx,hx'⟩ := exists_between hc
  have hv := h.strict ((lt_div_iff₀ hl').mpr hx)
  have hh := lower_eventual ((B.dimension P).trans hd) ((div_lt_iff₀ ha').mpr hx')
  obtain ⟨N,hN⟩ := eventually_atTop.mp hv
  obtain ⟨M,hM⟩ := eventually_atTop.mp hh
  let n := N+M+1
  have hn : 0 < n := by unfold n;omega
  have h₁ := hN (l*n) ((show N ≤ n by unfold n;omega).trans (Nat.le_mul_of_pos_left _ hl))
  have h₂ := hM (a*n) ((show M ≤ n by unfold n;omega).trans (Nat.le_mul_of_pos_left _ ha))
  rw [Nat.cast_mul,mul_pow,←mul_assoc,div_mul_cancel₀ _ hl'.ne'] at h₁
  rw [Nat.cast_mul,mul_pow,←mul_assoc,div_mul_cancel₀ _ ha'.ne'] at h₂
  have h₃ : load P T u (fun _ => 1) (l*n) < affineHilbertFunction (B.pull P) (a*n) :=
    by exact_mod_cast h₁.trans h₂
  obtain ⟨g,hg,hg',hv⟩ := interpolate_thick _ _ h₃
  exact ⟨n,hn,g,hg,hg',fun z hz => (sup_le_sup_left (thick_anti _ (Nat.le_succ _)) _) (hv z hz)⟩
end Dew71
end
end

/- AtlasDewSurface71 -/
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
theorem RateCap.uniform (h : RateCap B I T u (fun _ => 1) (d-1) b) (hb : 0 ≤ b)
    (hd : 1 < d) (hP : I ≤ P) (hp : P.IsPrime) (he : dim P = d)
    (hg : g ∉ P) {a : ℚ} (ha : Allowed B g a)
    (hv : ∀ z ∈ T, g ∈ P ⊔ thick (u z) l) (hl : 0 < l)
    (hc : b*a ≤ l*c) :
    Cap (load P T u (fun _ => 1)) d (c*coeff B P d) := by
  have H := h.cut hb hd hP hp he hg ha (v:=fun _ => l) hv
  have hw : (fun _ : J => 1 * l) = fun _ => l * 1 := by simp
  rw [hw,load_scale (w:=fun _ => 1)] at H
  refine cap_cancel H hl ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (coeff_nonneg he.le)
omit [Finite σ] [Finite τ] in
theorem lift_allowed {n : ℕ} (h : B.lifts g n) : Allowed B g n :=
  ⟨1,n,by decide,by simpa using h,by simp⟩
theorem reduce_step {a m : ℕ} (ha : a < m) (hl : 0 < l) :
    ((a:ℚ)/l * ((m+1:ℚ)/l))*l^2 < (m:ℚ)^2 := by
  have hx : (a:ℚ)+1 ≤ (m:ℚ) := by exact_mod_cast ha
  have h := mul_le_mul_of_nonneg_right hx (show 0 ≤ (m:ℚ)+1 by positivity)
  have h' : (a:ℚ)*(m+1) < (m:ℚ)^2 := by linarith
  convert h' using 1
  field_simp
theorem RateCap.reduce {a m : ℕ}
    (h : RateCap B I T u (fun _ => 1) 1 ((a:ℚ)/l))
    (hP : I ≤ P) (hp : P.IsPrime) (hd : dim P = 2)
    (ha : a < m) (hl : 0 < l)
    (hcap : Cap (load P T u (fun _ => 1)) 2
      ((a:ℚ)/l*((m+1:ℚ)/l)*coeff B P 2)) :
    Cap (load P T u (fun _ => 1)) 2 ((a:ℚ)/l*((m:ℚ)/l)*coeff B P 2) := by
  have hc := mul_lt_mul_of_pos_left (reduce_step ha hl) (coeff_pos (B:=B) hp.ne_top hd)
  rw [←mul_assoc,mul_comm (coeff B P 2)] at hc
  obtain ⟨n,hn,g,hg,hg',hv⟩ := rich hcap hd (Nat.zero_lt_of_lt ha) hl hc
  refine h.uniform (d:=2) (by positivity) (by decide) hP hp hd hg (lift_allowed hg') hv
    (by positivity) ?_
  rw [Nat.cast_mul,Nat.cast_mul]
  exact le_of_eq (by field_simp)
theorem RateCap.surface {a : ℕ} (h : RateCap B I T u (fun _ => 1) 1 ((a:ℚ)/l))
    (ha : 0 < a) (hl : 0 < l) :
    RateCap B I T u (fun _ => 1) 2 ((a:ℚ)/l*((a+1:ℚ)/l)) := by
  intro P hP hp hd
  let H (m : ℕ) := Cap (load P T u (fun _ => 1)) 2
    ((a:ℚ)/l*((m:ℚ)/l)*coeff B P 2)
  have hex : ∃ m, a < m ∧ H m := by
    obtain ⟨n,hn⟩ := exists_nat_gt ((T.card:ℚ)*l/((a:ℚ)/l))
    refine ⟨n+a+1,by omega,load_unit hd ?_⟩
    rw [div_lt_iff₀ (by positivity),mul_comm (n:ℚ)] at hn
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    exact hn.le.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (by omega)) (by positivity))
  obtain ⟨m,hm,hm'⟩ := hex
  have aux (n : ℕ) (hn : a < n) (hn' : H n) : H (a+1) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases he : n = a+1
      · rwa [←he]
      cases n with
      | zero => omega
      | succ n =>
        have hc : H n := h.reduce hP hp hd (by omega) hl (by simpa [H] using hn')
        exact ih n (by omega) (by omega) hc
  simpa [H] using aux m hm hm'
end Dew71
end
end

/- AtlasDewJets71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 3
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord}  {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}
structure JetData (f : Family) (ι : K →+* E) (u : E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (T : Finset K) (i : Coord) (n : ℕ) : Prop where
  constant : ∀ c, d (ι c) = 0
  unit : d u = 1
  char : ∀ m, m+1 < n → (m+1:E) ≠ 0
  fresh : ∀ a, nodeAt ι u a ≠ 0
  inside : T ⊆ f.labels
  values : Set.InjOn (fun z => j z 0) (T : Set K)
  init : ∀ z ∈ T, j z 0 = (translate ι u (f.g z)).coeff 0
  aligned : ∀ z ∈ T, Aligned d (j z) i
theorem JetData.inj (h : JetData f ι u d j T i n) : Set.InjOn j (T : Set K) :=
  fun _ hz _ hy h' => h.values hz hy (congrFun h' 0)
theorem JetData.sub {a : Coord} (h : JetData f ι u d j T i n)
    (hs : S ⊆ T) (ha : a ≤ i) : JetData f ι u d j S a n :=
  ⟨h.constant,h.unit,h.char,h.fresh,Subset.trans hs h.inside,h.values.mono hs,
    fun z hz => h.init z (hs hz),fun z hz => (h.aligned z (hs hz)).sub ha⟩
structure Speeds (B : Box Coord) (l s v : ℕ) : Prop where
  first : B.S = fun _ => 1
  second : B.T = Fin.val
  pos : 0 < l
  ordinary : 0 < s
  index : 0 < v
  horizontal : l*s ≤ B.a
  vertical : l*v ≤ B.b
theorem after_one (i j : Coord) :
    WeightCap (fun _ => 1) (1+0) (after i j : MvPolynomial Coord E) := by
  unfold after
  split
  · exact WeightCap.var _
  exact WeightCap.zero
theorem after_index (i j : Coord) :
    WeightCap Fin.val (j.val+1) (after i j : MvPolynomial Coord E) := by
  unfold after
  split
  · exact WeightCap.var _
  exact WeightCap.zero
structure Law (Q : MvPolynomial Coord E) (i : Coord) (b w : ℕ) : Prop where
  ordinary : Q.totalDegree ≤ b
  index : WeightCap Fin.val w Q
  upper : active Q i
theorem Law.first (h : Law Q i b w) (hs : 0 < s) (hb : 2*(b-1) ≤ s) :
    (Implicit.motion d (after i) Q i 0).Small (fun _ => 1) s :=
  Implicit.small _ _ _ _ _ (after_one i) (WeightCap.of_total h.ordinary) hs hb
theorem Law.second (h : Law Q i b w) (hw : 2*(w-i.val)+1 ≤ v) :
    (Implicit.motion d (after i) Q i 0).Small Fin.val v :=
  Implicit.small _ _ _ _ _ (after_index i) h.index (Nat.zero_le _) hw
theorem Law.allowed (h : Law Q i b w) (hc : Speeds B l s v) (hb : 2*(b-1) ≤ s)
    (hw : 2*(w-i.val)+1 ≤ v) :
    Allowed (B.chart E) (pderiv i Q) (1/(l:ℚ)) := by
  have hl := hc.pos
  refine ⟨l,1,hl,B.power (a:=s) (b:=v) ?_ ?_ hc.horizontal hc.vertical,?_⟩
  · rw [hc.first,one_mul]
    exact ((WeightCap.of_total h.ordinary).pd i).mono (by omega)
  · rw [hc.second,one_mul]
    exact (h.index.pd i).mono (by omega)
  rw [Nat.cast_one,mul_one_div,div_self (by positivity)]
end Dew71
end
end

/- AtlasDewStill71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable {R : Type} [CommRing R] {P : Ideal R} {D : Derivation ℤ R R}
  {f g : R} {m n : ℕ}
def Still (D : Derivation ℤ R R) (P : Ideal R) (n : ℕ) (f : R) :=
  ∀ i < n, D^[i] f ∈ P
def Tangent (D : Derivation ℤ R R) (P : Ideal R) := ∀ f ∈ P, D f ∈ P
theorem Tangent.still (h : Tangent D P) (hf : f ∈ P) (n : ℕ) : Still D P n f := by
  intro i hi
  clear hi
  induction i with
  | zero => exact hf
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact h _ ih
theorem iter_add (D : Derivation ℤ R R) (n : ℕ) (f g : R) :
    D^[n] (f+g) = D^[n] f + D^[n] g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,map_add,
      Function.iterate_succ_apply',Function.iterate_succ_apply']
theorem iter_product (D : Derivation ℤ R R) (n : ℕ) (f g : R) :
    D^[n+1] (f*g) = D^[n] (D f*g) + D^[n] (f*D g) := by
  rw [Function.iterate_succ_apply,Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm g,
    iter_add]
namespace Still
theorem mono (h : Still D P n f) (hm : m ≤ n) : Still D P m f :=
  fun i hi => h i (hi.trans_le hm)
theorem now (h : Still D P (n+1) f) : f ∈ P := h 0 (by omega)
theorem step (h : Still D P (n+1) f) : Still D P n (D f) :=
  fun i hi => h (i+1) (by omega)
theorem mul (h : Still D P n f) (g : R) : Still D P n (f*g) := by
  induction n generalizing f g with
  | zero => intro _ hi; omega
  | succ n ih =>
    rintro (_|i) hi
    · exact Ideal.mul_mem_right _ _ h.now
    rw [iter_product]
    exact P.add_mem (ih h.step _ i (by omega)) (ih (h.mono (Nat.le_succ _)) _ i (by omega))
theorem leading (h : Still D P n f) (g : R) :
    D^[n] (f*g) - D^[n] f*g ∈ P := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iter_product,Function.iterate_succ_apply,add_sub_right_comm]
    exact P.add_mem (ih h.step) (h.mul (D g) n (Nat.lt_succ_self _))
theorem next (h : Still D P n f) (g : R) :
    D^[n+1] (f*g) - D^[n+1] f*g - (n+1:R)*D^[n] f*D g ∈ P := by
  induction n generalizing f with
  | zero =>
    rw [iter_product]
    simp
  | succ n ih =>
    have h₁ := ih h.step
    have h₂ := h.leading (D g)
    convert P.add_mem h₁ h₂ using 1
    rw [iter_product,Function.iterate_succ_apply (n:=n+1),
      Function.iterate_succ_apply (n:=n) D f,Nat.cast_add_one]
    ring
def ideal (D : Derivation ℤ R R) (P : Ideal R) (n : ℕ) : Ideal R where
  carrier := {f | Still D P n f}
  zero_mem' := by
    intro i hi
    clear hi
    have he : D^[i] 0 = 0 := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply',ih,map_zero]
    rw [he]
    exact P.zero_mem
  add_mem' := by
    intro f g hf hg i hi
    rw [iter_add]
    exact P.add_mem (hf i hi) (hg i hi)
  smul_mem' := by
    intro r f hf
    rw [smul_eq_mul,mul_comm]
    exact Still.mul hf r
theorem mem_ideal : f ∈ ideal D P n ↔ Still D P n f := Iff.rfl
theorem cancel (hp : P.IsPrime) (hg : g ∈ P) (ht : D g ∉ P)
    (hc : ∀ i : ℕ, i < n → (i+1:R) ∉ P) (h : Still D P (n+1) (f*g)) :
    Still D P n f := by
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hh : Still D P i f := fun j hj => ih j hj (hj.trans hi)
    have h₁ := P.sub_mem (h (i+1) (by omega)) (Ideal.mul_mem_left P (D^[i+1] f) hg)
    have h₂ := P.sub_mem h₁ (hh.next g)
    rw [sub_sub_cancel] at h₂
    exact (hp.mem_or_mem ((hp.mem_or_mem h₂).resolve_right ht)).resolve_left (hc i hi)
end Still
end Dew71
end
end

/- AtlasDewFraction71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open scoped Classical
variable {R E F : Type} [CommRing R] [Field E] [Field F]
  {φ : R →+* F} {D : Derivation ℤ R R}
def Fractions (φ : R →+* F) : Prop :=
  ∀ x, ∃ a b, φ b ≠ 0 ∧ φ a = x * φ b
def DifferentialAt (φ : R →+* F) (D : Derivation ℤ R R) (x y : F) :=
  ∃ a b, φ b ≠ 0 ∧ φ a = x * φ b ∧ φ (D a) = y*φ b + x*φ (D b)
namespace DifferentialAt
variable {x y z w : F}
theorem mapped (φ : R →+* F) (D : Derivation ℤ R R) (a : R) :
    DifferentialAt φ D (φ a) (φ (D a)) :=
  ⟨a,1,by simp,by simp,by simp⟩
theorem exists_value (h : Fractions φ) (D : Derivation ℤ R R) (x : F) :
    ∃ y, DifferentialAt φ D x y := by
  obtain ⟨a,b,hb,he⟩ := h x
  refine ⟨(φ (D a) - x*φ (D b))/φ b,a,b,hb,he,?_⟩
  rw [div_mul_cancel₀ _ hb,sub_add_cancel]
theorem unique (ht : Tangent D (RingHom.ker φ))
    (h : DifferentialAt φ D x y) (h' : DifferentialAt φ D x z) : y = z := by
  obtain ⟨a,b,hb,ha,h₁⟩ := h
  obtain ⟨c,d,hd,hc,h₂⟩ := h'
  have h₀ : a*d-c*b ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker,map_sub,map_mul,map_mul,ha,hc]
    ring
  have he := RingHom.mem_ker.mp (ht _ h₀)
  rw [map_sub,Derivation.leibniz,Derivation.leibniz] at he
  simp only [smul_eq_mul,map_sub,map_add,map_mul,ha,hc,h₁,h₂] at he
  apply mul_left_cancel₀ hb
  apply mul_left_cancel₀ hd
  linear_combination he
theorem add (h : DifferentialAt φ D x y) (h' : DifferentialAt φ D z w) :
    DifferentialAt φ D (x+z) (y+w) := by
  obtain ⟨a,b,hb,ha,h₁⟩ := h
  obtain ⟨c,d,hd,hc,h₂⟩ := h'
  refine ⟨a*d+c*b,b*d,by rw [map_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,ha,hc];ring
  simp only [map_add,Derivation.leibniz,smul_eq_mul,map_mul,ha,hc,h₁,h₂]
  ring
theorem mul (h : DifferentialAt φ D x y) (h' : DifferentialAt φ D z w) :
    DifferentialAt φ D (x*z) (x*w+z*y) := by
  obtain ⟨a,b,hb,ha,h₁⟩ := h
  obtain ⟨c,d,hd,hc,h₂⟩ := h'
  refine ⟨a*c,b*d,by rw [map_mul];exact mul_ne_zero hb hd,?_,?_⟩
  · rw [map_mul,map_mul,ha,hc];ring
  simp only [map_add,Derivation.leibniz,smul_eq_mul,map_mul,ha,hc,h₁,h₂]
  ring
end DifferentialAt
theorem Fractions.extend (h : Fractions φ) (ht : Tangent D (RingHom.ker φ)) :
    ∃ d : Derivation ℤ F F, ∀ a, d (φ a) = φ (D a) := by
  choose g hg using DifferentialAt.exists_value h D
  let f : F →+ F :=
    { toFun := g
      map_zero' := (hg 0).unique ht (by simpa using DifferentialAt.mapped φ D 0)
      map_add' := fun x y => (hg _).unique ht ((hg x).add (hg y)) }
  let d : Derivation ℤ F F := Derivation.mk' f.toIntLinearMap (fun x y =>
    (hg _).unique ht ((hg x).mul (hg y)))
  exact ⟨d,fun a => (hg _).unique ht (DifferentialAt.mapped φ D a)⟩
theorem fraction_point (P : Ideal R) (hp : P.IsPrime) :
    ∃ (F : Type) (_ : Field F) (φ : R →+* F), P = RingHom.ker φ ∧ Fractions φ := by
  let _ := hp
  let A := R ⧸ P
  let F := FractionRing A
  let ρ := algebraMap A F
  refine ⟨F,inferInstance,ρ.comp (Ideal.Quotient.mk P),?_,?_⟩
  · ext a
    rw [RingHom.mem_ker,RingHom.comp_apply,map_eq_zero_iff ρ (IsFractionRing.injective A F),
      Ideal.Quotient.eq_zero_iff_mem]
  intro x
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (A:=A) x
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective b
  have hv : ρ (Ideal.Quotient.mk P v) ≠ 0 :=
    (map_ne_zero_iff ρ (IsFractionRing.injective A F)).mpr (nonZeroDivisors.ne_zero hb)
  exact ⟨u,v,hv,(div_eq_iff hv).mp he⟩
end Dew71
end
end

/- AtlasDewSweep71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {a b k m n x : ℕ} {A B P Q V W : Polynomial E}
def sweep (d : Derivation ℤ E E) : Derivation ℤ (Polynomial E) (Polynomial E) :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs - derivative'.restrictScalars ℤ
theorem sweep_coeff (d : Derivation ℤ E E) (P : Polynomial E) (i : ℕ) :
    (sweep d P).coeff i = d (P.coeff i) - (i+1:E)*P.coeff (i+1) := by
  change (PolynomialModule.equivPolynomialSelf (d.mapCoeffs P) - derivative P).coeff i = _
  rw [coeff_sub,coeff_derivative,mul_comm]
  rfl
theorem sweep_C (d : Derivation ℤ E E) (a : E) : sweep d (C a) = C (d a) := by
  ext i
  rw [sweep_coeff,coeff_C,coeff_C,coeff_C]
  split_ifs <;> simp_all
theorem sweep_X (d : Derivation ℤ E E) : sweep d Polynomial.X = -1 := by
  ext i
  rw [sweep_coeff]
  cases i <;> simp [coeff_X,coeff_one]
  split <;> simp
theorem sweep_degree (d : Derivation ℤ E E) (A : Polynomial E) :
    (sweep d A).natDegree ≤ A.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [sweep_coeff,coeff_eq_zero_of_natDegree_lt hi,
    coeff_eq_zero_of_natDegree_lt (show A.natDegree < i+1 by omega),map_zero,mul_zero,sub_zero]
theorem sweep_last (d : Derivation ℤ E E) (A : Polynomial E) :
    (sweep d A).coeff A.natDegree = d A.leadingCoeff := by
  rw [sweep_coeff,coeff_eq_zero_of_natDegree_lt (lt_add_one A.natDegree),mul_zero,sub_zero]
  rfl
def Horizontal (d : Derivation ℤ E E) (n : ℕ) (A : Polynomial E) :=
  Polynomial.X^n ∣ sweep d A
namespace Horizontal
theorem of_zero (h : sweep d A = 0) : Horizontal d n A := by rw [Horizontal,h];exact dvd_zero _
theorem mono (h : Horizontal d n A) (hm : m ≤ n) : Horizontal d m A :=
  (pow_dvd_pow _ hm).trans h
theorem add (h : Horizontal d n A) (h' : Horizontal d n B) : Horizontal d n (A+B) := by
  rw [Horizontal,map_add];exact dvd_add h h'
theorem sub (h : Horizontal d n A) (h' : Horizontal d n B) : Horizontal d n (A-B) := by
  rw [Horizontal,map_sub];exact dvd_sub h h'
theorem mul (h : Horizontal d n A) (h' : Horizontal d n B) : Horizontal d n (A*B) := by
  rw [Horizontal,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact dvd_add (dvd_mul_of_dvd_right h' _) (dvd_mul_of_dvd_right h _)
theorem drop (h : Polynomial.X^(n+1) ∣ A) : Horizontal d n A := by
  rw [Horizontal,Polynomial.X_pow_dvd_iff]
  rw [Polynomial.X_pow_dvd_iff] at h
  intro i hi
  rw [sweep_coeff,h i (by omega),h (i+1) (by omega),map_zero,mul_zero,sub_zero]
theorem recurrence : Horizontal d n A ↔
    ∀ i < n, d (A.coeff i) = (i+1:E)*A.coeff (i+1) := by
  simp only [Horizontal,Polynomial.X_pow_dvd_iff,sweep_coeff,sub_eq_zero]
theorem extend_order (h : Horizontal d n A) (h₀ : A.coeff 0 = 0)
    (hc : ∀ i < n, (i+1:E) ≠ 0) : Polynomial.X^(n+1) ∣ A := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro i hi
  induction i with
  | zero => exact h₀
  | succ i ih =>
    exact (mul_eq_zero.mp (((recurrence.mp h _ (by omega)).symm).trans
      (by rw [ih (by omega),map_zero]))).resolve_left (hc i (by omega))
end Horizontal
end Dew71
end
end

/- AtlasDewHorizontal71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {a b k m n x : ℕ} {A B P Q V W : Polynomial E}
theorem square_primitive (h : Approx V W k b A B)
    (hv : ¬ Polynomial.X ∣ V) (hw : ¬ Polynomial.X ∣ W) :
    ∃ x, k ≤ x ∧ x < b ∧ Nonempty (Primitive V W k x (2*x+2)) := by
  obtain ⟨hl,hm⟩ := h.nonzero hv hw
  obtain ⟨L,P,Q,hL,hP,hQ,hcop,rfl,rfl⟩ := coprime_pair hl hm
  obtain ⟨_,ha,hb,hc⟩ := h
  rw [natDegree_mul hL hP] at ha
  rw [natDegree_mul hL hQ] at hb
  let x := max (P.natDegree-k) (Q.natDegree+k)
  have hx : x = max (P.natDegree-k) (Q.natDegree+k) := rfl
  refine ⟨x,by omega,by omega,⟨⟨P,Q,hP,hQ,hcop,by omega,by omega,by omega,?_⟩⟩⟩
  apply order_cancel_degree hL (by omega : L.natDegree+(2*x+2) ≤ 2*b)
  rwa [show L*(V*P+W*Q) = V*(L*P)+W*(L*Q) by ring]
namespace Primitive
variable (p : Primitive V W k x (2*x+2))
theorem scalar_sweep (hv : ¬ Polynomial.X ∣ V)
    (h₁ : Horizontal d (2*x+1) V) (h₂ : Horizontal d (2*x+1) W) :
    ∃ z : E, sweep d p.A = C z*p.A ∧ sweep d p.B = C z*p.B := by
  obtain ⟨L,hL,hA,hB⟩ := (p.kernel (L:=sweep d p.A) (M:=sweep d p.B) (k:=1)
    hv (by omega) (by decide)).mp (by
      refine ⟨(sweep_degree _ _).trans_lt (Nat.lt_succ_of_le p.capA),
        (Nat.add_le_add_right (sweep_degree _ _) _).trans_lt (Nat.lt_succ_of_le p.capB),?_⟩
      have hh := Horizontal.drop (d:=d) (n:=2*x+1) p.contact
      have hh' := dvd_add (dvd_mul_of_dvd_right h₁ p.A) (dvd_mul_of_dvd_right h₂ p.B)
      have ht := dvd_sub hh hh'
      rw [map_add,Derivation.leibniz,Derivation.leibniz] at ht
      simp only [smul_eq_mul] at ht
      convert ht using 1
      ring)
  have he := eq_C_of_natDegree_eq_zero (show L.natDegree = 0 by omega)
  exact ⟨L.coeff 0,by rw [←he,hA],by rw [←he,hB]⟩
include p in
theorem normalized (hv : ¬ Polynomial.X ∣ V)
    (h₁ : Horizontal d (2*x+1) V) (h₂ : Horizontal d (2*x+1) W) :
    ∃ q : Primitive V W k x (2*x+2), sweep d q.A = 0 ∧ sweep d q.B = 0 := by
  obtain ⟨z,hA,hB⟩ := p.scalar_sweep hv h₁ h₂
  let a := p.A.leadingCoeff
  have ha : a ≠ 0 := leadingCoeff_ne_zero.mpr p.nonzeroA
  have h₀ : d a = z*a := by
    rw [show a=p.A.leadingCoeff from rfl,←sweep_last,hA,coeff_C_mul]
    rfl
  have hi : d a⁻¹ + a⁻¹*z = 0 := by
    have ht := d.leibniz a a⁻¹
    rw [mul_inv_cancel₀ ha,Derivation.map_one_eq_zero,h₀,smul_eq_mul,smul_eq_mul] at ht
    apply mul_left_cancel₀ ha
    rw [mul_zero]
    linear_combination -ht
  have norm {T : Polynomial E} (hT : sweep d T = C z*T) :
      sweep d (C a⁻¹*T) = 0 := by
    rw [Derivation.leibniz,hT,sweep_C,smul_eq_mul,smul_eq_mul]
    calc
      _ = C (d a⁻¹ + a⁻¹*z)*T := by rw [map_add,map_mul];ring
      _ = 0 := by rw [hi,map_zero,zero_mul]
  have he : C a⁻¹ * C a = 1 := by rw [←map_mul,inv_mul_cancel₀ ha,map_one]
  have hu : C a⁻¹ ≠ (0:Polynomial E) := left_ne_zero_of_mul_eq_one he
  have hcop : IsCoprime (C a⁻¹*p.A) (C a⁻¹*p.B) := by
    obtain ⟨L,M,h⟩ := p.gcd
    refine ⟨C a*L,C a*M,?_⟩
    calc
      _ = (C a⁻¹*C a)*(L*p.A+M*p.B) := by ring
      _ = 1 := by rw [he,h,one_mul]
  have hd (T : Polynomial E) : (C a⁻¹*T).natDegree = T.natDegree :=
    natDegree_C_mul (inv_ne_zero ha)
  refine ⟨⟨_,_,mul_ne_zero hu p.nonzeroA,mul_ne_zero hu p.nonzeroB,hcop,
    (hd _).trans_le p.capA,by rw [hd];exact p.capB,by rw [hd,hd];exact p.full,?_⟩,
    norm hA,norm hB⟩
  rw [show V*(C a⁻¹*p.A) + W*(C a⁻¹*p.B) = C a⁻¹*(V*p.A+W*p.B) by ring]
  exact dvd_mul_of_dvd_right p.contact _
end Primitive
end Dew71
end
end

/- AtlasDewCenter71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {a b k m n x : ℕ} {A B P Q V W : Polynomial E}
variable {u : E}
def coeffDer (d : Derivation ℤ E E) : Derivation ℤ (Polynomial E) (Polynomial E) :=
  PolynomialModule.equivPolynomialSelf.compDer d.mapCoeffs
theorem coeffDer_coeff (d : Derivation ℤ E E) (P : Polynomial E) (i : ℕ) :
    (coeffDer d P).coeff i = d (P.coeff i) := rfl
theorem coeffDer_C (d : Derivation ℤ E E) (a : E) :
    coeffDer d (C a) = C (d a) := by
  ext i;rw [coeffDer_coeff,coeff_C,coeff_C];split <;> simp
theorem translate_sweep (hu : d u = 1) (P : Polynomial E) :
    sweep d (taylor u P) = taylor u (coeffDer d P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add _ p q,map_add,hp,hq,map_add,map_add]
  | monomial n a =>
    induction n with
    | zero =>
      rw [←C_mul_X_pow_eq_monomial,pow_zero,mul_one,taylor_C,sweep_C,coeffDer_C,taylor_C]
    | succ n ih =>
      have hX : coeffDer d Polynomial.X = 0 := by
        ext i;rw [coeffDer_coeff,coeff_X];split <;> simp
      rw [mono_next,taylor_mul,Derivation.leibniz,Derivation.leibniz,
        smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,ih,hX,
        taylor_X,map_add _ Polynomial.X,sweep_X,sweep_C,hu,map_one,neg_add_cancel,
        mul_zero,zero_add,mul_zero,zero_add,taylor_mul,taylor_X]
theorem sweep_back (hu : d u = 1) (hp : sweep d P = 0) :
    coeffDer d (taylor (-u) P) = 0 := by
  have hh := translate_sweep hu (taylor (-u) P)
  rw [taylor_taylor,add_neg_cancel,taylor_zero,hp] at hh
  have he := congrArg (taylor (-u)) hh.symm
  rwa [taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at he
theorem const_zero (hu : d u = 1) (hp : coeffDer d P = 0)
    (hc : ∀ i < P.natDegree, (i+1:E) ≠ 0) (he : eval u P = 0) : P = 0 := by
  have hh : Horizontal d P.natDegree (taylor u P) :=
    Horizontal.of_zero (by rw [translate_sweep hu,hp,map_zero])
  have h0 : (taylor u P).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero,taylor_eval,zero_add,he]
  have hs : (taylor u P).natDegree < P.natDegree+1 := by rw [natDegree_taylor];omega
  have h := small_power hs (hh.extend_order h0 hc)
  have he := congrArg (taylor (-u)) h
  rwa [taylor_taylor,neg_add_cancel,taylor_zero,map_zero] at he
theorem coeffDer_map (φ : F →+* E) (hd : ∀ x, d (φ x) = 0) (p : Polynomial F) :
    coeffDer d (p.map φ) = 0 := by
  ext i;rw [coeffDer_coeff,coeff_map,hd,coeff_zero]
end Dew71
end
end

/- AtlasDewFreshBase71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
def NaturalDeriv (k : Type) [Field k] [Algebra (Polynomial k) E]
    (d : Derivation ℤ E E) :=
  ∀ p : Polynomial k, d (algebraMap (Polynomial k) E p) = algebraMap (Polynomial k) E (derivative p)
theorem fractions_field (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] : Fractions (algebraMap (Polynomial k) E) := by
  intro z
  obtain ⟨p,q,hq,h⟩ := IsFractionRing.div_surjective (Polynomial k) z
  have hn : algebraMap (Polynomial k) E q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr (nonZeroDivisors.ne_zero hq)
  exact ⟨p,q,hn,(div_eq_iff hn).mp h⟩
theorem natural_exists (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] : ∃ d : Derivation ℤ E E,NaturalDeriv k d := by
  let D : Derivation ℤ (Polynomial k) (Polynomial k) := derivative'.restrictScalars ℤ
  apply (fractions_field k E).extend (D:=D)
  intro f hf
  have h0 := IsFractionRing.injective (Polynomial k) E
    ((RingHom.mem_ker.mp hf).trans (map_zero _).symm)
  rw [h0,map_zero]
  exact zero_mem _
theorem NaturalDeriv.var (h : NaturalDeriv k d) : d (ν Polynomial.X) = 1 := by
  rw [h,derivative_X,map_one]
theorem NaturalDeriv.constant (h : NaturalDeriv k d) (a : k) :
    d (lifted E a) = 0 := by
  change d (ν (C a)) = 0
  rw [h,derivative_C,map_zero]
variable [Algebra k F]
def freshMap (k E F H : Type) [Field k] [Field E] [Field F] [Field H]
    [Algebra k F] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
    [Algebra (Polynomial F) H] [IsFractionRing (Polynomial F) H] : E →+* H :=
  IsFractionRing.lift (g:=(algebraMap (Polynomial F) H).comp (mapRingHom (algebraMap k F)))
    ((IsFractionRing.injective ..).comp (Polynomial.map_injective _ (algebraMap k F).injective))
theorem freshMap_apply (p : Polynomial k) :
    freshMap k E F H (ν p) = κ (p.map (algebraMap k F)) :=
  IsFractionRing.lift_algebraMap _ p
variable [Algebra E H]
theorem Fresh.deriv (h : Fresh k F E H)
    (he : NaturalDeriv k d) (hf : NaturalDeriv F δ) (a : E) :
    δ (algebraMap E H a) = algebraMap E H (d a) := by
  let f := algebraMap E H
  have hp (p : Polynomial k) : δ (f (ν p)) = f (d (ν p)) := by
    unfold f
    rw [he,h,h,hf,derivative_map]
  obtain ⟨p,q,hq,h'⟩ := fractions_field k E a
  apply mul_left_cancel₀ ((map_ne_zero_iff f f.injective).mpr hq)
  have hh := hp p
  rw [h',map_mul,Derivation.leibniz,Derivation.leibniz,hp q,map_add,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,map_mul,map_mul] at hh
  exact add_left_cancel hh
end Dew71
end
end

/- AtlasDewSpecial71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F} {a b : H}
  {σ : Type} {φ : MvPolynomial σ E →+* F} {ψ : MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
def Same (v x : F) (a : H) :=
  ∃ p q : Polynomial F, eval v q ≠ 0 ∧ eval v p = x*eval v q ∧ κ p = a*κ q
theorem Same.add (h : Same v x a) (g : Same v y b) : Same v (x+y) (a+b) := by
  obtain ⟨p,q,hq,hp,hp'⟩ := h
  obtain ⟨r,s,hs,hr,hr'⟩ := g
  refine ⟨p*s+q*r,q*s,by rw [eval_mul];exact mul_ne_zero hq hs,?_,?_⟩
  · rw [eval_add,eval_mul,eval_mul,eval_mul,hp,hr];ring
  · rw [map_add,map_mul,map_mul,map_mul,hp',hr'];ring
theorem Same.mul (h : Same v x a) (g : Same v y b) : Same v (x*y) (a*b) := by
  obtain ⟨p,q,hq,hp,hp'⟩ := h
  obtain ⟨r,s,hs,hr,hr'⟩ := g
  refine ⟨p*r,q*s,by rw [eval_mul];exact mul_ne_zero hq hs,?_,?_⟩
  · rw [eval_mul,eval_mul,hp,hr];ring
  · rw [map_mul,map_mul,hp',hr'];ring
theorem Same.zero (h : Same v x a) (ha : a = 0) : x = 0 := by
  subst a
  obtain ⟨p,q,hq,hp,hp'⟩ := h
  rw [zero_mul] at hp'
  have he := (map_eq_zero_iff κ (IsFractionRing.injective ..)).mp hp'
  rw [he,eval_zero] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_right hq
theorem same_map (ρ : E →+* F) [Algebra k F]
    (hc : ∀ a : k, ρ (lifted E a) = algebraMap k F a)
    (p : Polynomial k) :
    eval (ρ (ν Polynomial.X)) (p.map (algebraMap k F)) = ρ (ν p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add,eval_add,hp,hq,map_add,map_add]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,
      map_X,eval_mul,eval_C,eval_X_pow,map_mul,map_mul,map_pow,map_pow,←hc]
    rfl
variable [Algebra k F] [Algebra E H]
theorem Fresh.same (h : Fresh k F E H) (ρ : E →+* F)
    (hc : ∀ a : k, ρ (lifted E a) = algebraMap k F a) (w : E) :
    Same (ρ (ν Polynomial.X)) (ρ w) (algebraMap E H w) := by
  obtain ⟨p,q,hq,he⟩ := fractions_field k E w
  refine ⟨p.map (algebraMap k F),q.map (algebraMap k F),?_,?_,?_⟩
  · rw [same_map ρ hc]
    exact (map_ne_zero_iff _ ρ.injective).mpr hq
  · rw [same_map ρ hc,same_map ρ hc,he,map_mul]
  · rw [←h,←h,he,map_mul]
theorem same_polynomial (hc : ∀ a, Same v (φ (MvPolynomial.C a)) (ψ (MvPolynomial.C a)))
    (hv : ∀ i,Same v (φ (MvPolynomial.X i)) (ψ (MvPolynomial.X i))) (p : MvPolynomial σ E) :
    Same v (φ p) (ψ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact hc a
  | add _ _ h g => rw [map_add,map_add];exact h.add g
  | mul_X _ i h => rw [map_mul,map_mul];exact h.mul (hv i)
theorem same_prime (hc : ∀ a, Same v (φ (MvPolynomial.C a)) (ψ (MvPolynomial.C a)))
    (hv : ∀ i,Same v (φ (MvPolynomial.X i)) (ψ (MvPolynomial.X i))) :
    RingHom.ker ψ ≤ RingHom.ker φ :=
  fun p hp => (same_polynomial hc hv p).zero hp
end Dew71
end
end

/- AtlasDewMinor71 -/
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
  {d x k a b m n t r c s : ℕ} {w : σ → ℕ}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}
theorem price_pad {I : Type} [Fintype I] [DecidableEq I]
    {M : Matrix I I (MvPolynomial σ E)} {l q : ℕ}
    (u v h : I → ℕ)
    (hh : ∀ i j, Priced w c (h i) (u i) (v j) (M i j))
    (hu : l + (∑ i,u i) ≤ r + ∑ i,v i) (ht : (∑ i,h i) ≤ q)
    (hD : WeightCap w c D) :
    WeightCap w (r*c+q) (D^l * M.det) := by
  rw [det_apply',mul_sum]
  refine WeightCap.sum fun π _ => ?_
  rw [←map_intCast (MvPolynomial.C (σ:=σ) (R:=E)),mul_left_comm]
  refine WeightCap.scal ?_ _
  by_cases he : ∏ i, M (π i) i = 0
  · rw [he,mul_zero]
    exact WeightCap.zero
  have hc (i : I) := hh (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
  apply ((hD.pow l).mul (WeightCap.prod (fun i _ => (hc i).2))).mono
  rw [sum_add_distrib,←sum_mul,Equiv.sum_comp π h,←add_assoc,←add_mul]
  refine Nat.add_le_add (Nat.mul_le_mul_right c ?_) ht
  have hu' : l + ((∑ i,(u (π i)-v i))+(∑ i,v i)) ≤ r + ∑ i,v i := by
    rw [←sum_add_distrib]
    simp_rw [fun i => Nat.sub_add_cancel (hc i).1]
    rwa [Equiv.sum_comp π u]
  omega
def chooseRows (E : Type) [CommRing E] (f : Fin k → Col a b) :=
  (1 : Matrix (Col a b) (Col a b) E).submatrix f id
theorem chooseRows_map {R S : Type} [CommRing R] [CommRing S]
    (η : R →+* S) (f : Fin k → Col a b) :
    (chooseRows R f).map η = chooseRows S f := by
  ext i j : 1
  simp [chooseRows,Matrix.one_apply]
theorem chooseRows_mul {R : Type} [CommRing R]
    (f : Fin k → Col a b) (M : Matrix (Col a b) (Fin k) R) :
    (chooseRows R f) * M = M.submatrix f id := by
  ext i j : 1
  change ((1 : Matrix (Col a b) (Col a b) R) * M) (f i) j = M (f i) j
  exact congrArg (fun N : Matrix (Col a b) (Fin k) R => N (f i) j) (Matrix.one_mul M)
theorem chooseRows_scale {R : Type} [CommRing R] (e : (Fin m ⊕ Fin k) ≃ Col a b)
    (D : R) (P Q : Polynomial R) (f : Fin k → Col a b) :
    D^baseWeight a b * stackDet e (tableau P Q a b m) (chooseRows R f) =
    D^(∑ i, index (f i)) * stackDet e (panel D P Q a b m) (chooseRows R f) := by
  let g : Fin m ⊕ Fin k → R := Sum.elim (fun _ => 1) (fun i => D^index (f i))
  let h : Fin m ⊕ Fin k → R := fun i => D^index (e i)
  have hg : D^(∑ i, index (f i)) = ∏ i, g i := by
    simp [g,Fintype.prod_sum_type,prod_pow_eq_pow_sum]
  have hh : D^baseWeight a b = ∏ i,h i := by
    unfold h baseWeight
    rw [prod_pow_eq_pow_sum,Equiv.sum_comp e index]
  rw [hh,hg,stackDet,stackDet,←det_mul_row,←det_mul_column]
  congr 1
  ext i j
  cases i with
  | inl i =>
    change D^index (e j)*shiftRow P Q i (e j) = 1*(D^index (e j)*shiftRow P Q i (e j))
    rw [one_mul]
  | inr i =>
    change D^index (e j)*chooseRows R f i (e j) = D^index (f i)*chooseRows R f i (e j)
    simp only [chooseRows,submatrix_apply,id_eq,Matrix.one_apply]
    split_ifs with he
    · rw [he]
    · rw [mul_zero,mul_zero]
theorem Budget.minor (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (e : (Fin m ⊕ Fin k) ≃ Col a b) (f : Fin k → Col a b)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n)
    (hf : (∑ i,index (f i)) ≤ tailWeight t k) :
    WeightCap w (tariff d x k t*c+m*s)
      (D^(tailWeight t k - ∑ i,index (f i)) *
       stackDet e (tableau P Q a b m) (chooseRows _ f)) := by
  let L : Fin m ⊕ Fin k → ℕ := Sum.elim Fin.val (fun i => index (f i))
  let J : Fin m ⊕ Fin k → ℕ := Sum.elim (fun _ => s) (fun _ => 0)
  refine price_pad L (fun i => index (e i)) J ?_ ?_ ?_ hD
  · rintro (i|i) j
    · exact h.row (i.isLt.trans_le hn) (e j)
    · change Priced w c 0 (index (f i)) (index (e j)) (chooseRows _ f i (e j))
      simp only [chooseRows,submatrix_apply,id_eq,Matrix.one_apply]
      split_ifs with he
      · rw [he]
        exact fun _ => ⟨le_rfl,WeightCap.one.mono (Nat.zero_le _)⟩
      · exact fun h => (h rfl).elim
  · rw [Equiv.sum_comp e index,Fintype.sum_sum_type]
    change _ + (ladder m + (∑ i,index (f i))) ≤ _ + baseWeight a b
    have := price_identity ha hb hm hd t
    omega
  · simp [J,Fintype.sum_sum_type]
end Dew71
end
end

/- AtlasDewPlate71 -/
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
  {d x k a b m n t r c s : ℕ} {w : σ → ℕ}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}
theorem shift_limit (ha : A.natDegree ≤ t) (hb : B.natDegree ≤ t)
    {f : Fin k → Col a b} (hf : tailWeight t k < (∑ i,index (f i))) :
    (chooseRows F f * shifts A B a b k).det = 0 := by
  rw [chooseRows_mul,det_apply']
  refine sum_eq_zero fun π _ => ?_
  suffices H : ∏ i, (shifts A B a b k) (f (π i)) i = 0 from (mul_eq_zero_of_right _ H)
  by_contra he
  have hi (i : Fin k) : index (f (π i)) ≤ t+i.val := by
    have hn := prod_ne_zero_iff.mp he i (mem_univ i)
    by_contra! h
    apply hn
    cases hj : f (π i) with
    | inl j =>
      rw [hj] at h
      change (A * Polynomial.X^i.val).coeff j = 0
      exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
        (by rw [natDegree_X_pow]; exact (Nat.add_le_add_right ha _).trans_lt h))
    | inr j =>
      rw [hj] at h
      change (B * Polynomial.X^i.val).coeff j = 0
      exact coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt
        (by rw [natDegree_X_pow]; exact (Nat.add_le_add_right hb _).trans_lt h))
  apply hf.not_ge
  have h := sum_le_sum (s:=univ) (fun i _ => hi i)
  rw [Equiv.sum_comp π (fun i => index (f i)),sum_add_distrib] at h
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,tailWeight,ladder] using h
def Fits (φ : MvPolynomial σ E →+* F) (w : σ → ℕ) (m : ℕ) (v : F) :=
  ∃ g, WeightCap w m g ∧ φ g = v
theorem Fits.zero : Fits φ w m 0 := ⟨0,WeightCap.zero,map_zero _⟩
theorem Fits.sum {ι : Type} {S : Finset ι} {v : ι → F}
    (h : ∀ i ∈ S, Fits φ w m (v i)) : Fits φ w m (∑ i ∈ S,v i) := by
  choose! g hc he using h
  exact ⟨_,WeightCap.sum hc,by rw [map_sum]; exact sum_congr rfl he⟩
theorem Fits.scal {v : F} (h : Fits φ w m v) (hc : ∀ y, φ (MvPolynomial.C y) = ρ y)
    (z : E) : Fits φ w m (ρ z * v) := by
  obtain ⟨g,hg,rfl⟩ := h
  exact ⟨_,hg.scal z,by rw [map_mul,hc]⟩
namespace Common
variable (H : Common φ ρ e D P Q A B)
include H
theorem minor (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n)
    (f : Fin k → Col a b) :
    Fits φ w (tariff d x k (x+d)*c+m*s)
      (((φ D)^baseWeight a b)⁻¹ * ((φ D)^tailWeight (x+d) k *
        φ (stackDet e (panel D P Q a b m) (chooseRows _ f)))) := by
  rcases le_or_gt (∑ i,index (f i)) (tailWeight (x+d) k) with hf|hf
  · refine ⟨_,h.minor hD e f ha hb hm hd hn hf,?_⟩
    apply mul_left_cancel₀ (pow_ne_zero (baseWeight a b) H.unit)
    rw [mul_inv_cancel_left₀ (pow_ne_zero _ H.unit)]
    rw [←map_pow,←map_mul,←map_pow,←map_mul]
    apply congrArg φ
    rw [mul_left_comm,chooseRows_scale,←mul_assoc,←pow_add,Nat.sub_add_cancel hf]
  have hc := H.mul (chooseRows E f)
  rw [chooseRows_map,chooseRows_map,shift_limit (A:=A) (B:=B)
    (by have := H.capA; omega) (by have := H.capB;omega) hf,mul_zero] at hc
  rw [hc,mul_zero,mul_zero]
  exact Fits.zero
theorem all (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n)
    (N : Matrix (Fin k) (Col a b) E) :
    Fits φ w (tariff d x k (x+d)*c+m*s)
      ((((φ D)^baseWeight a b)⁻¹ * (φ D)^tailWeight (x+d) k * H.c) *
        (N.map ρ * shifts A B a b k).det) := by
  rw [mul_assoc,mul_assoc,←H.mul,← Matrix.mul_one (N.map MvPolynomial.C),
    stack_sum,map_sum,mul_sum,mul_sum]
  refine Fits.sum fun f _ => ?_
  have hh := (H.minor h hD ha hb hm hd hn f).scal H.coeff (∏ i,N i (f i))
  rw [map_mul,map_prod]
  simp_rw [Matrix.map_apply,H.coeff]
  rw [map_prod] at hh
  rw [mul_left_comm ((φ D)^tailWeight (x+d) k),mul_left_comm (((φ D)^baseWeight a b)⁻¹)]
  exact hh
end Common
end Dew71
end
end

/- AtlasDewVander71 -/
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
  {d x k a b m n t r c s : ℕ} {w : σ → ℕ}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}
def readRow (u : Fin k → E) (y : Fin k → Bool) (a b : ℕ) : Matrix (Fin k) (Col a b) E :=
  Matrix.of fun i j => eval (u i) (pairColumns (if y i then 1 else 0) (if y i then 0 else 1) j)
theorem readRow_mul (ha : A.natDegree+k ≤ a) (hb : B.natDegree+k ≤ b)
    (u : Fin k → E) (y : Fin k → Bool) (ρ : E →+* F) (i j : Fin k) :
    ((readRow u y a b).map ρ * shifts A B a b k) i j =
      eval (ρ (u i)) (if y i then A else B) * ρ (u i ^ j.val) := by
  let U : Polynomial F := if y i then 1 else 0
  let V : Polynomial F := if y i then 0 else 1
  let L := fun i : Fin k => leval (ρ (u i))
  have hrow (l : Col a b) :
      (readRow u y a b).map ρ i l = completion U V L a b i l := by
    change ρ (eval (u i) (pairColumns _ _ l)) = eval (ρ (u i)) (pairColumns U V l)
    cases l <;> cases hy : y i <;> simp [pairColumns,U,V,hy]
  rw [Matrix.mul_apply]
  simp_rw [hrow]
  rw [←Matrix.mul_apply,completion_mul A B U V L ha hb i j]
  change eval _ _ = _
  cases hy : y i <;> simp [U,V,hy]
theorem readRow_det (ha : A.natDegree+k ≤ a) (hb : B.natDegree+k ≤ b)
    (u : Fin k → E) (y : Fin k → Bool) (ρ : E →+* F) :
    ((readRow u y a b).map ρ * shifts A B a b k).det =
      (∏ i,eval (ρ (u i)) (if y i then A else B)) * ρ (vandermonde u).det := by
  rw [RingHom.map_det,←det_mul_column]
  congr 1
  ext i j
  exact readRow_mul ha hb u y ρ i j
theorem Common.evals (H : Common φ ρ e D P Q A B)
    (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n)
    (u : Fin k → E) (hu : Function.Injective u) (y : Fin k → Bool) :
    Fits φ w (tariff d x k (x+d)*c+m*s)
      ((((φ D)^baseWeight a b)⁻¹ * (φ D)^tailWeight (x+d) k * H.c) *
        ∏ i,eval (ρ (u i)) (if y i then A else B)) := by
  have hh := (H.all h hD ha hb hm hd hn (readRow u y a b)).scal H.coeff
    (vandermonde u).det⁻¹
  rw [readRow_det H.capA H.capB,map_inv₀,←mul_assoc _ _ (ρ (vandermonde u).det),
    mul_left_comm,inv_mul_cancel₀
      ((map_ne_zero_iff _ ρ.injective).mpr (det_vandermonde_ne_zero_iff.mpr hu)),mul_one] at hh
  exact hh
end Dew71
end
end

/- AtlasDewInterpolate71 -/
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
  {d x k a b m n t r c s : ℕ} {w : σ → ℕ}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}
theorem vander_eval (ρ : E →+* F) (u : Fin k → E) (h : A.natDegree < k) :
    (vandermonde u).map ρ *ᵥ toFn k A = fun i => eval (ρ (u i)) A := by
  funext i
  have he := functional_sum (leval (ρ (u i))) 1 (toFn k A)
  rw [ofFn_comp_toFn_eq_id_of_natDegree_lt h,one_mul] at he
  refine Eq.trans ?_ he
  unfold mulVec dotProduct
  refine sum_congr rfl fun j _ => ?_
  change ρ (u i ^ j.val) * _ = eval _ _ * _
  rw [one_mul,eval_X_pow,map_pow]
theorem Fits.coeff_of_eval [Infinite E] (hc : ∀ y, φ (MvPolynomial.C y) = ρ y)
    (S : Set E) (hS : S.Finite) (v : F) (w : σ → ℕ) (m : ℕ)
    (h : ∀ z ∉ S, Fits φ w m (v * eval (ρ z) A)) (l : ℕ) :
    Fits φ w m (v * A.coeff l) := by
  let k := A.natDegree+1
  let e := hS.infinite_compl.natEmbedding _
  let u := fun i : Fin k => (e i.val).val
  have hu : Function.Injective u :=
    fun _ _ h => Fin.ext (e.injective (Subtype.ext h))
  have hv := nonsing_inv_mul (vandermonde u)
    (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hu))
  have hI := congrArg (fun M : Matrix (Fin k) (Fin k) E => M.map ρ) hv
  rw [Matrix.map_mul,Matrix.map_one] at hI <;> try simp
  have he : ((vandermonde u)⁻¹).map ρ *ᵥ (fun i => eval (ρ (u i)) A) = toFn k A := by
    rw [←vander_eval ρ u (show A.natDegree < k from Nat.lt_succ_self _),
      mulVec_mulVec,hI,one_mulVec]
  by_cases hl : l < k
  · change Fits φ w m (v * toFn k A ⟨l,hl⟩)
    rw [←he,mulVec,dotProduct,mul_sum]
    refine Fits.sum fun i _ => ?_
    rw [Matrix.map_apply,mul_left_comm]
    exact (h (u i) (e i.val).property).scal hc _
  rw [coeff_eq_zero_of_natDegree_lt (by unfold k at hl;omega),mul_zero]
  exact Fits.zero
end Dew71
end
end

/- AtlasDewBlock71 -/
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
  {d x k a b m n t r c s : ℕ} {w : σ → ℕ}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}
theorem Fits.prod_coeff [Infinite E] (hc : ∀ y, φ (MvPolynomial.C y) = ρ y)
    (p : Fin k → Polynomial F) (v : F)
    (h : ∀ u : Fin k → E, Function.Injective u →
      Fits φ w m (v * ∏ i,eval (ρ (u i)) (p i))) (l : Fin k → ℕ) :
    Fits φ w m (v * ∏ i,(p i).coeff (l i)) := by
  let g := fun (s : Finset (Fin k)) (u : Fin k → E) (i : Fin k) =>
    if i ∈ s then (p i).coeff (l i) else eval (ρ (u i)) (p i)
  have hS (s : Finset (Fin k)) (u : Fin k → E) (hu : ∀ i ∉ s, ∀ j ∉ s, u i = u j → i=j) :
      Fits φ w m (v * ∏ i,g s u i) := by
    induction s using Finset.induction_on generalizing u with
    | empty =>
      simpa [g] using h u (fun i j hh => hu i (by simp) j (by simp) hh)
    | @insert i s hi ih =>
      rw [←prod_erase_mul _ _ (mem_univ i),←mul_assoc,show g (insert i s) u i = _ from
        if_pos (mem_insert_self i s)]
      refine Fits.coeff_of_eval hc (Set.range u) (Set.finite_range _) _ _ _ ?_ _
      intro z hz
      let u' := Function.update u i z
      have hu' : ∀ a ∉ s, ∀ b ∉ s, u' a = u' b → a=b := by
        intro a ha b hb he
        by_cases ha' : a=i
        · subst a
          by_contra hb'
          simp only [u',Function.update_self,Function.update_of_ne (Ne.symm hb')] at he
          exact hz ⟨b,he.symm⟩
        by_cases hb' : b=i
        · subst b
          simp only [u',Function.update_self,Function.update_of_ne ha'] at he
          exact (hz ⟨a,he⟩).elim
        apply hu a (by simp [ha,ha']) b (by simp [hb,hb'])
        simpa [u',ha',hb'] using he
      have hv := ih u' hu'
      have he : (∏ j ∈ univ.erase i, g s u' j) =
          ∏ j ∈ univ.erase i, g (insert i s) u j := by
        apply prod_congr rfl
        intro j hj
        simp [g,u',(mem_erase.mp hj).1]
      rw [←prod_erase_mul _ _ (mem_univ i),he,←mul_assoc] at hv
      simpa only [g,u',if_neg hi,Function.update_self] using hv
  simpa [g] using hS univ (fun _ => 0) (by simp)
theorem Common.block [Infinite E] (H : Common φ ρ e D P Q A B)
    (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n) :
    ∃ v : F, v ≠ 0 ∧ ∀ (y : Fin k → Bool) (l : Fin k → ℕ),
      Fits φ w (tariff d x k (x+d)*c+m*s)
        (v * ∏ i,(if y i then A else B).coeff (l i)) := by
  refine ⟨(((φ D)^baseWeight a b)⁻¹ * (φ D)^tailWeight (x+d) k * H.c),
    mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ H.unit))
      (pow_ne_zero _ H.unit)) H.ne,fun y l => ?_⟩
  exact Fits.prod_coeff H.coeff (fun i => if y i then A else B) _
    (fun u hu => H.evals h hD ha hb hm hd hn u hu y) l
end Dew71
end
end
end AgMerge_Frost087

section AgMerge_Frost088
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewTransverse71 -/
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
variable {D : Derivation ℤ (MvPolynomial σ E) (MvPolynomial σ E)}
  {n p : ℕ}
theorem coeff_mono (hi : I ≤ P) (hd : dim I ≤ d) :
    coeff B P d ≤ coeff B I d := by
  have h : B.pull I ≤ B.pull P := Ideal.comap_mono hi
  have h₁ := (B.dimension I).trans_le hd
  exact Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le
    ((natDegree_affineHilbertPolynomial_le_of_le h).trans h₁) h₁
      (eventually_eval_affineHilbertPolynomial_le_of_le h)
theorem Still.coefficient (hp : P.IsPrime) (hg : g ∈ P) (ht : D g ∉ P)
    (hc : ∀ i : ℕ, i < n → (i+1:MvPolynomial σ E) ∉ P)
    (hd : dim I ≤ d) (h : I ≤ Still.ideal D P n) :
    n*coeff B P d ≤ coeff B I d := by
  induction n generalizing I with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact coeff_nonneg hd
  | succ n ih =>
    have h₁ : I ⊔ Ideal.span {g} ≤ P :=
      sup_le (fun f hf => Still.now (mem_ideal.mp (h hf))) ((Ideal.span_singleton_le_iff_mem _).mpr hg)
    have h₂ : I.colon {g} ≤ Still.ideal D P n := by
      intro f hf
      have hfg := Submodule.mem_colon_singleton.mp hf
      rw [smul_eq_mul] at hfg
      exact Still.cancel hp hg ht (fun i hi => hc i (by omega)) (mem_ideal.mp (h hfg))
    have h₃ := ih (fun i hi => hc i (by omega))
      ((natDegree_affineHilbertPolynomial_le_of_le (I:=I) (show I ≤ I.colon {g} from Ideal.le_colon)).trans hd) h₂
    have h₄ := coeff_mono (B:=B) h₁ ((natDegree_affineHilbertPolynomial_le_of_le le_sup_left).trans hd)
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]
    exact (add_le_add h₄ h₃).trans (coeff_step hd g)
omit [Finite σ] in
theorem excludes_cast [CharP E p] (hp : P.IsPrime) (hn : n < p) :
    ∀ i : ℕ, i < n → (i+1:MvPolynomial σ E) ∉ P := by
  intro i hi ht
  have hc : (↑(i+1:ℕ) : E) ≠ 0 :=
    fun h => Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((CharP.cast_eq_zero_iff E p _).mp h)
  have he := Ideal.mul_mem_left P (C ((↑(i+1:ℕ) : E)⁻¹)) ht
  rw [←Nat.cast_add_one,←map_natCast (MvPolynomial.C (σ:=σ) (R:=E)),←map_mul,
    inv_mul_cancel₀ hc,map_one] at he
  exact hp.ne_top ((Ideal.eq_top_iff_one _).mpr he)
theorem Tangent.of_budget [CharP E p] (hp : P.IsPrime)
    (hn : n < p) (hd : dim I ≤ d) (h : I ≤ Still.ideal D P n)
    (hc : coeff B I d < n*coeff B P d) : Tangent D P := by
  intro g hg
  by_contra ht
  exact hc.not_ge (Still.coefficient hp hg ht (excludes_cast hp hn) hd h)
end Dew71
end
end

/- AtlasDewPreserve71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical
local notation "Coord" => Fin 3
variable {E : Type} [Field E] {n p : ℕ}
  {P : Ideal (MvPolynomial Coord E)} {H F Q : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
namespace Tangent
section
variable {R : Type} [CommRing R] {δ : Derivation ℤ R R} {I J : Ideal R}
theorem multiply (h : Tangent δ I) (h' : Tangent δ J) : Tangent δ (I*J) := by
  intro x hx
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b]
    exact (I*J).add_mem (Ideal.mul_mem_mul ha (h' _ hb)) (Ideal.mul_mem_mul (h _ ha) hb)
  rw [map_add]
  exact (I*J).add_mem ha hb
theorem power (h : Tangent δ I) (n : ℕ) : Tangent δ (I^n) := by
  induction n with
  | zero => intro _ _;simp
  | succ n ih => rw [pow_succ];exact ih.multiply h
theorem principal {Q : R} (h : δ Q ∈ Ideal.span {Q}) : Tangent δ (Ideal.span {Q}) := by
  intro f hf
  obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp hf
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self Q))
    (Ideal.mul_mem_left _ _ h)
theorem inside (h : Tangent δ I) (hI : I ≤ J) {f : R} (hf : f ∈ I) (n : ℕ) :
    Still δ J n f := fun i hi => hI (h.still hf n i hi)
end
theorem thickened {σ : Type} [Fintype σ] {d : Derivation ℤ E E}
    {x : σ → E} {V : σ → MvPolynomial σ E} {A : MvPolynomial σ E}
    (hv : ∀ i, eval x (V i) = eval x A * d (x i)) (n : ℕ) :
    Tangent (dr d A V) (thick x n) := by
  rw [thick_eq_pow]
  apply Tangent.power
  intro Q hQ
  rw [thick_one,aeval_eq_eval] at hQ ⊢
  rw [dr_eval _ _ _ _ hv,hQ,map_zero,mul_zero]
end Tangent
end Dew71
end
end

/- AtlasDewDriven71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 3
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord}  {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}
variable {M : Motion E Coord} {R : MvPolynomial Coord E} {c : ℚ} {m : ℕ}
def Motion.differential (M : Motion E Coord) (d : Derivation ℤ E E) := dr d M.D M.v
theorem Motion.Small.growth {W : Coord → ℕ} {k : ℕ} (h : M.Small W s)
    (hQ : WeightCap W (k*s) Q) :
    WeightCap W ((k+1)*s) (M.differential d Q) := by
  rw [Nat.succ_mul]
  exact dr_cap _ _ _ h.denom h.velocity hQ
theorem freeze_full (x : Coord → E) : freeze 2 x = x := by
  funext k
  rw [freeze,ite_eq_left (by omega)]
def scalarMotion (d : Derivation ℤ E E) (Q : MvPolynomial Coord E) :=
  Implicit.motion d (after 2) Q 2 0
theorem scalar_fixed (d : Derivation ℤ E E) (Q : MvPolynomial Coord E) :
    (scalarMotion d Q).differential d Q = 0 := by
  have h := Implicit.delta_Q d (after 2) Q 2
  rw [Implicit.delta,dr_apply] at h
  unfold scalarMotion Motion.differential
  rw [dr_apply]
  simp only [Implicit.motion,mul_assoc]
  rw [←mul_sum,←mul_add,h,mul_zero]
theorem Aligned.full_regular (ha : Aligned d x 2)
    (hQ : eval x Q = 0) (hA : eval x (pderiv 2 Q) ≠ 0) :
    (scalarMotion d Q).Regular d x :=
  by simpa only [freeze_full,scalarMotion] using ha.regular (fun _ _ => by omega) hQ hA
end Dew71
end
end

/- AtlasDewCheck71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 3
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord}  {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}
variable {M : Motion E Coord} {c : ℚ}
def Motion.check (M : Motion E Coord) (d : Derivation ℤ E E)
    {f : Family} (basis : f.Basis) (ι : K →+* E) (u : E) (n y : ℕ) :=
  (square (basis.sourceL ι u M.D (M.flow d) n) (basis.sourceR ι u M.D (M.flow d) n)
    (y+basis.d) (y-basis.d)).det
theorem Motion.Small.check {W : Coord → ℕ} (h : M.Small W s) (d : Derivation ℤ E E)
    (basis : f.Basis) (ι : K →+* E) (u : E) {y : ℕ}
    (hy : basis.d ≤ y) (hn : 2*y ≤ n) :
    WeightCap W ((y*y+2*y-basis.d*basis.d)*s) (M.check d basis ι u n y) := by
  have hh := (basis.source_budget (G:=M.flow d) (n:=n) ι u h.denom
    (fun _ _ => h.flow d _)).square hy hn
  have he : y*y + 2*y - basis.d*basis.d = y*y - basis.d*basis.d + 2*y := by
    have := Nat.mul_le_mul hy hy
    omega
  rw [he,add_mul]
  exact hh
theorem JetData.check (h : JetData f ι u d j T i n)
    (hm : ∀ z ∈ T, M.Regular d (j z)) (h₀ : M.value = 0)
    (basis : f.Basis) {y δ : ℕ} (hδ : f.gap=δ) (hy : δ ≤ y) (hn : 2*y ≤ n) :
    ∀ z ∈ T, M.check d basis ι u n y ∈ thick (j z) (y-δ) := by
  intro z hz
  have hc : ∀ a ∈ T, j a M.value = (translate ι u (f.g a)).coeff 0 :=
    by rw [h₀];exact h.init
  have hh := M.sample_stream hm hc h.constant h.unit h.char z hz
  exact (basis.source_sample ι u z (hm _ hz).unit hh).square (h.inside hz) hδ hy hn
end Dew71
end
end

/- AtlasDewOrbit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 3) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 3)}
  {n a b k x : ℕ} {u : E} {ι : K →+* E}
structure Orbit (φ : MvPolynomial (Fin 3) E →+* F) (M : Motion E (Fin 3))
    (d : Derivation ℤ E E) (δ : Derivation ℤ F F) : Prop where
  coeff : ∀ P, φ (M.differential d P) = φ M.D * δ (φ P)
  denom : φ M.D ≠ 0
  rate : φ M.R = δ (φ M.D)
namespace Orbit
theorem exists_orbit (h : Fractions φ) (ht : Tangent (M.differential d) (RingHom.ker φ))
    (hu : φ M.D ≠ 0) (hr : φ (M.differential d M.D) = φ M.D * φ M.R) :
    ∃ δ, Orbit φ M d δ := by
  obtain ⟨D,hD⟩ := h.extend ht
  let δ : Derivation ℤ F F := (φ M.D)⁻¹ • D
  have he (P : MvPolynomial (Fin 3) E) : φ (M.differential d P) = φ M.D * δ (φ P) := by
    change _ = φ M.D * ((φ M.D)⁻¹ * D (φ P))
    rw [←mul_assoc,mul_inv_cancel₀ hu,one_mul,hD]
  exact ⟨δ,he,hu,mul_left_cancel₀ hu (hr.symm.trans (he _))⟩
theorem base (h : Orbit φ M d δ) (c : E) :
    δ (φ (C c)) = φ (C (d c)) := by
  apply mul_left_cancel₀ h.denom
  rw [←h.coeff,Motion.differential,dr_C,map_mul]
theorem recurrence_aux (δ : Derivation ℤ F F) (a z y : F) (i : ℕ)
    (ha : a ≠ 0)
    (h : a^(i+1)*y = (i+1:F)⁻¹ * (a*δ (a^i*z) - (i:F)*(δ a*(a^i*z))))
    (hi : (i+1:F) ≠ 0) :
    δ z = (i+1:F)*y := by
  have h₀ := advance δ a z (δ z/(i+1:F)) i hi (by rw [mul_div_cancel₀ _ hi])
  rw [mul_assoc (i:F)] at h₀
  have he := mul_left_cancel₀ (pow_ne_zero (i+1) ha) (h.trans h₀)
  rw [he,mul_div_cancel₀ _ hi]
theorem horizontal (h : Orbit φ M d δ) (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0) :
    Horizontal δ (n-1) (unwind φ M.D (M.flow d) n) := by
  rw [Horizontal.recurrence]
  intro i hi
  have hi' : i+1 < n := by omega
  have hi₀ : (i+1:F) ≠ 0 := by
    have he := (map_ne_zero_iff (φ.comp MvPolynomial.C)
      (RingHom.injective _)).mpr (hc i hi')
    simpa using he
  apply recurrence_aux _ (φ M.D) _ _ _ h.denom _ hi₀
  have hh := unwind_coeff h.denom (M.flow d) _ hi'
  rw [Motion.flow,Motion.step,←Motion.differential,map_mul,map_sub,map_mul,map_mul,h.coeff,
    h.rate,unwind_coeff h.denom _ i (by omega : i<n)] at hh
  have he : φ (C (i+1:E)⁻¹) = (i+1:F)⁻¹ := by
    change (φ.comp C) _ = _
    rw [map_inv₀,map_add,map_natCast,map_one]
  rw [he] at hh
  simpa only [map_natCast,map_add,map_one] using hh.symm
end Orbit
end Dew71
end
end

/- AtlasDewContinuation71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {a b k m n x : ℕ} {A B P Q V W : Polynomial E}
theorem continuation
    (hc : ∀ i < n, (i+1:E) ≠ 0)
    (hv : ¬ Polynomial.X ∣ V) (hw : ¬ Polynomial.X ∣ W)
    (h₁ : Horizontal d n V) (h₂ : Horizontal d n W)
    (hx : k < x) (hn : 2*x ≤ n+1)
    (hs : (square V W (x+k) (x-k)).det = 0) :
    ∃ y, k ≤ y ∧ y < x ∧ ∃ q : Primitive V W k y (n+1),
      sweep d q.A = 0 ∧ sweep d q.B = 0 := by
  obtain ⟨A,B,ha⟩ := approx_of_singular hx hs
  obtain ⟨y,hy,hxy,⟨p⟩⟩ := square_primitive ha hv hw
  have hd : 2*y+1 ≤ n := by omega
  obtain ⟨q,hA,hB⟩ := p.normalized hv (h₁.mono hd) (h₂.mono hd)
  have H := (h₁.mul (Horizontal.of_zero hA)).add (h₂.mul (Horizontal.of_zero hB))
  have hcontact := H.extend_order (X_pow_dvd_iff.mp q.contact 0 (by omega)) hc
  exact ⟨y,hy,hxy,⟨q.A,q.B,q.nonzeroA,q.nonzeroB,q.gcd,
    q.capA,q.capB,q.full,hcontact⟩,hA,hB⟩
theorem continue_n (hn : 2*x ≤ n) (hc : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hv : ¬ Polynomial.X ∣ V) (hw : ¬ Polynomial.X ∣ W)
    (h₁ : Horizontal d (n-1) V) (h₂ : Horizontal d (n-1) W)
    (hx : k < x) (hs : (square V W (x+k) (x-k)).det = 0) :
    ∃ y, k ≤ y ∧ y < x ∧ ∃ q : Primitive V W k y n,
      sweep d q.A = 0 ∧ sweep d q.B = 0 := by
  have hh := continuation (n:=n-1) (fun i hi => hc i (by omega)) hv hw h₁ h₂ hx (by omega) hs
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh
end Dew71
end
end

/- AtlasDewPair71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 3) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 3)}
  {n a b k x : ℕ} {u : E} {ι : K →+* E}
variable {f : Family} {b : f.Basis}
def baseMap (φ : MvPolynomial (Fin 3) E →+* F) : E →+* F :=
  φ.comp MvPolynomial.C
def row (φ : MvPolynomial (Fin 3) E →+* F) (ι : K →+* E) (u : E)
    (G : Polynomial F) (P Q : Polynomial K) :=
  (translate ι u P).map (baseMap φ) - (translate ι u Q).map (baseMap φ)*G
abbrev ProjectivePair (φ : MvPolynomial (Fin 3) E →+* F) (b : f.Basis)
    (ι : K →+* E) (u : E) (G : Polynomial F) (x n : ℕ) :=
  Primitive (row φ ι u G b.P b.Q) (row φ ι u G b.R b.S) b.d x n
namespace Orbit
variable (h : Orbit φ M d δ)
include h
theorem translate_fixed (hc : ∀ a, d (ι a) = 0) (hu : d u = 1) (P : Polynomial K) :
    sweep δ ((translate ι u P).map (baseMap φ)) = 0 := by
  have hρ (a : E) : δ (baseMap φ a) = baseMap φ (d a) := h.base a
  ext i
  rw [sweep_coeff,coeff_map,coeff_map,hρ,translated_derivative hc hu,
    map_mul,map_add,map_natCast,map_one,sub_self,coeff_zero]
theorem horizontal_row (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0) (P Q : Polynomial K) :
    Horizontal δ (n-1) (row φ ι u (unwind φ M.D (M.flow d) n) P Q) :=
  (Horizontal.of_zero (n:=n-1) (h.translate_fixed hc hu P)).sub
    ((Horizontal.of_zero (n:=n-1) (h.translate_fixed hc hu Q)).mul (h.horizontal hchar))
theorem pair (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i, nodeAt ι u i ≠ 0)
    (hm : ∀ c, φ (MvPolynomial.X M.value) ≠ baseMap φ c)
    (hx : b.d < x) (hn : 2*x ≤ n) (hs : φ (M.check d b ι u n x) = 0) :
    ∃ y, b.d ≤ y ∧ y < x ∧
      ∃ q : ProjectivePair φ b ι u (unwind φ M.D (M.flow d) n) y n,
        sweep δ q.A = 0 ∧ sweep δ q.B = 0 := by
  have hh := b.source_generic ι u hf (φ:=φ) (ρ:=baseMap φ) (G:=M.flow d)
    (fun _ => rfl) h.denom (by rw [Motion.flow];exact hm) (by omega : 0<n)
  have hv := (hh.presents.square_zero (by omega : x+b.d+(x-b.d) ≤ n)).mp hs
  have hc' (i : ℕ) (hi : i+1 < n) : (i+1:F) ≠ 0 := by
    simpa only [map_add,map_natCast,map_one] using
      (map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr (hchar i hi)
  have hm₁ := h.horizontal_row hc hu hchar b.P b.Q
  have hm₂ := h.horizontal_row hc hu hchar b.R b.S
  exact continue_n (d:=δ) (E:=F) (k:=b.d) (x:=x) hn hc' hh.liveL hh.liveR hm₁ hm₂ hx hv
end Orbit
end Dew71
end
end

/- AtlasDewRecon71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "Coord" => Fin 3
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord}  {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}
variable {F : Type} [Field F] {φ : MvPolynomial Coord E →+* F} {c : ℚ} {m : ℕ}
theorem scalar_rate (d : Derivation ℤ E E) (Q : MvPolynomial Coord E) :
    (scalarMotion d Q).differential d (scalarMotion d Q).D =
      (scalarMotion d Q).D * (scalarMotion d Q).R := by
  have he (P : MvPolynomial Coord E) :
      (scalarMotion d Q).differential d P =
        pderiv 2 Q * (Implicit.delta d (after 2) Q 2 P) := by
    unfold scalarMotion Motion.differential Implicit.delta
    rw [dr_apply,dr_apply]
    simp only [Implicit.motion,mul_add,mul_sum,mul_assoc]
  rw [he]
  simp only [scalarMotion,Implicit.motion,Derivation.leibniz,smul_eq_mul]
  ring
structure Reconstruction (φ : MvPolynomial Coord E →+* F) (basis : f.Basis)
    (ι : K →+* E) (u : E) (M : Motion E Coord) (d : Derivation ℤ E E)
    (n x : ℕ) where
  deriv : Derivation ℤ F F
  orbit : Orbit φ M d deriv
  moving : ∀ a, φ (MvPolynomial.X M.value) ≠ baseMap φ a
  clear : Fractions φ
  size : ℕ
  lower : basis.d ≤ size
  upper : size < x
  pair : ProjectivePair φ basis ι u (unwind φ M.D (M.flow d) n) size n
  left : sweep deriv pair.A = 0
  right : sweep deriv pair.B = 0
end Dew71
end
namespace Dew71
structure Rate where
  x : ℕ
def Rate.wt (r : Rate) (d : ℕ) := r.x*r.x + 2*r.x - d*d
structure Rate.Valid (r : Rate) (d : ℕ) : Prop where
  degree : d ≤ 20985
  upper : r.x ≤ 41970
  charges : (r.x+d+2)*1000000 + r.wt d ≤ 65000000000
end Dew71
end

/- AtlasDewBack71 -/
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
  {d x k a b m n t r c s : ℕ} {w : σ → ℕ}
  {φ : MvPolynomial σ E →+* F} {ρ : E →+* F}
  {e : (Fin m ⊕ Fin k) ≃ Col a b}
def back (ρ : E →+* F) (u : E) (z : F) (A : Polynomial F) :=
  C z * taylor (-(ρ u)) A
theorem back_eval (u y : E) (z : F) :
    eval (ρ y) (back ρ u z A) = z * eval (ρ (y-u)) A := by
  rw [back,eval_mul,eval_C,taylor_eval,map_sub,sub_eq_add_neg]
theorem back_degree (ρ : E →+* F) (u : E) {z : F} (hz : z ≠ 0) (A : Polynomial F) :
    (back ρ u z A).natDegree = A.natDegree := by
  rw [back,natDegree_C_mul hz,natDegree_taylor]
theorem back_fixed {δ : Derivation ℤ F F} {u : E}
    (hu : δ (ρ u) = 1) (hA : sweep δ A = 0) {z : F} (hz : δ z = 0) :
    coeffDer δ (back ρ u z A) = 0 := by
  rw [back,Derivation.leibniz,sweep_back hu hA,coeffDer_C,hz,map_zero,smul_zero,smul_zero,zero_add]
theorem back_unit (ρ : E →+* F) (u : E) (hA : A ≠ 0) :
    (back ρ u A.leadingCoeff⁻¹ A).coeff A.natDegree = 1 := by
  rw [back,coeff_C_mul,coeff_taylor_natDegree,
    inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hA)]
theorem back_scale_fixed {δ : Derivation ℤ F F} {v : F}
    (hv : δ v = 1) (hA : sweep δ A = 0) : δ A.leadingCoeff⁻¹ = 0 := by
  have h := congrArg (fun p : Polynomial F => p.coeff A.natDegree) (sweep_back hv hA)
  rw [coeffDer_coeff,coeff_taylor_natDegree,coeff_zero] at h
  rw [Derivation.leibniz_inv,h]
  simp
theorem Common.back [Infinite E] (H : Common φ ρ e D P Q A B)
    (h : Budget w c s n P Q) (hD : WeightCap w c D)
    (ha : a=x+d+k) (hb : b+d=x+k) (hm : m=2*x+k) (hd : d ≤ x) (hn : m ≤ n)
    (u : E) {z : F} (hz : z ≠ 0) :
    ∃ v : F, v ≠ 0 ∧ ∀ (y : Fin k → Bool) (l : Fin k → ℕ),
      Fits φ w (tariff d x k (x+d)*c+m*s)
        (v * ∏ i,(if y i then Dew71.back ρ u z A else Dew71.back ρ u z B).coeff (l i)) := by
  let g := ((φ D)^baseWeight a b)⁻¹ * (φ D)^tailWeight (x+d) k * H.c
  have hg : g ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ H.unit))
      (pow_ne_zero _ H.unit)) H.ne
  refine ⟨g * (z^k)⁻¹,mul_ne_zero hg (inv_ne_zero (pow_ne_zero _ hz)),fun y l => ?_⟩
  refine Fits.prod_coeff H.coeff
    (fun i => if y i then Dew71.back ρ u z A else Dew71.back ρ u z B) _ ?_ l
  intro p hp
  have he (i : Fin k) :
      eval (ρ (p i)) (if y i then Dew71.back ρ u z A else Dew71.back ρ u z B) =
      z * eval (ρ (p i-u)) (if y i then A else B) := by
    cases hy : y i <;> exact back_eval _ _ _
  simp_rw [he]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_assoc g,
    inv_mul_cancel_left₀ (pow_ne_zero _ hz)]
  exact H.evals h hD ha hb hm hd hn (fun i => p i-u)
    (fun _ _ h => hp (sub_left_inj.mp h)) y
end Dew71
end
end

/- AtlasDewBlockBound71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 3) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 3)}
  {n a k x s : ℕ} {w : Fin 3 → ℕ} {r : Rate} {u : E} {ι : K →+* E}
variable {f : Family} {b : f.Basis}
theorem Rate.Valid.block (h : r.Valid a) (hk : k = 1000000)
    (hd : a ≤ x) (hx : x < r.x) (s : ℕ) :
    tariff a x k (x+a)*s+(2*x+k)*s ≤ k*(65000*s) := by
  rw [←add_mul,←mul_assoc]
  apply Nat.mul_le_mul_right
  have hh := h.charges
  have h1 := Nat.mul_le_mul hd hd
  have h2 := Nat.mul_le_mul hx.le hx.le
  unfold Rate.wt at hh
  unfold tariff
  rw [←hk] at hh
  have he : k*65000 = 65000000000 := by rw [hk]
  rw [he]
  have h3 := Nat.mul_le_mul_right k (Nat.add_le_add_right hx.le a)
  rw [mul_comm k (x+a)]
  rw [show r.x+a+2 = (r.x+a)+2 from rfl,add_mul] at hh
  omega
namespace Reconstruction
variable (h : Reconstruction φ b ι u M d n x)
def A := back (baseMap φ) u h.pair.A.leadingCoeff⁻¹ h.pair.A
def B := back (baseMap φ) u h.pair.A.leadingCoeff⁻¹ h.pair.B
include h in
theorem center (hu : d u = 1) : h.deriv (baseMap φ u) = 1 := by
  have he : h.deriv (baseMap φ u) = baseMap φ (d u) := h.orbit.base _
  rw [he,hu,map_one]
include h in
theorem fixed (hu : d u = 1) : coeffDer h.deriv h.A = 0 ∧ coeffDer h.deriv h.B = 0 :=
  let hf := back_scale_fixed (h.center hu) h.left
  ⟨back_fixed (h.center hu) h.left hf,back_fixed (h.center hu) h.right hf⟩
include h in
theorem normalized : h.A.coeff h.pair.A.natDegree = 1 :=
  back_unit _ _ h.pair.nonzeroA
theorem block_aux [Infinite E] (g : Reconstruction φ b ι u M d n r.x)
    (hr : r.Valid b.d) (hk : k = 1000000)
    (hf : ∀ i, nodeAt ι u i ≠ 0) (hn : 2*r.x+k ≤ n) (hs : M.Small w s) :
    ∃ v : F, v ≠ 0 ∧ ∀ (y : Fin k → Bool) (l : Fin k → ℕ),
      Fits φ w (k*(65000*s)) (v * ∏ i,(if y i then g.A else g.B).coeff (l i)) := by
  have hd := g.lower
  have hx := g.upper
  have hk' : 0 < k := by omega
  have hm : 2*g.size+k ≤ n := by omega
  let e : (Fin (2*g.size+k) ⊕ Fin k) ≃ Col (g.size+b.d+k) (g.size-b.d+k) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hh := b.source_generic ι u hf (φ:=φ) (ρ:=baseMap φ) (G:=M.flow d)
    (fun _ => rfl) g.orbit.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  let H := Classical.choice (g.pair.common hh.coeff hh.presents hh.liveL
    rfl (by omega) rfl hm hm hk' e)
  have hc := b.source_budget (G:=M.flow d) (n:=n) ι u hs.denom (fun _ _ => hs.flow d _)
  obtain ⟨v,hv,he⟩ := H.back hc hs.denom rfl (by omega) rfl hd hm u
    (inv_ne_zero (leadingCoeff_ne_zero.mpr g.pair.nonzeroA))
  refine ⟨v,hv,fun y l => ?_⟩
  obtain ⟨p,hp,he'⟩ := he y l
  exact ⟨p,hp.mono (hr.block hk hd hx _),he'⟩
end Reconstruction
end Dew71
end
end

/- AtlasDewOrigin71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 3) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 3)}
  {n a k x s : ℕ} {w : Fin 3 → ℕ} {r : Rate} {u : E} {ι : K →+* E}
variable {f : Family} {b : f.Basis}
variable {χ : K →+* F} {z v : F} {P Q A B : Polynomial F}
theorem shifted_value (ρ : E →+* F) (ι : K →+* E) (u : E) (P : Polynomial K) :
    eval 0 ((translate ι u P).map ρ) = eval (ρ u) (P.map (ρ.comp ι)) := by
  rw [translate,map_taylor,taylor_eval,zero_add,Polynomial.map_map]
theorem back_value (ρ : E →+* F) (u : E) (z : F) (P : Polynomial F) :
    eval (ρ u) (back ρ u z P) = z*eval 0 P := by
  rw [back_eval,sub_self,map_zero]
theorem back_coprime (h : IsCoprime P Q) (ρ : E →+* F) (u : E) (hz : z ≠ 0) :
    IsCoprime (back ρ u z P) (back ρ u z Q) := by
  obtain ⟨x,y,he⟩ := h.map (taylorAlgHom (-(ρ u))).toRingHom
  change x*taylor _ P + y*taylor _ Q = 1 at he
  refine ⟨C z⁻¹*x,C z⁻¹*y,?_⟩
  rw [back,back,mul_mul_mul_comm,mul_mul_mul_comm (C z⁻¹) y,
    ←map_mul,inv_mul_cancel₀ hz,map_one,one_mul,one_mul,he]
theorem back_ne (ρ : E →+* F) (u : E) (hz : z ≠ 0) (hp : P ≠ 0) :
    back ρ u z P ≠ 0 :=
  mul_ne_zero (C_ne_zero.mpr hz)
    ((map_ne_zero_iff (taylorAlgHom (-(ρ u))) (taylorEquiv (-(ρ u))).injective).mpr hp)
theorem mix_unit (b : f.Basis) (h : IsCoprime A B)
    (hf : ∀ i, χ (P1.node i) ≠ v)
    (hv : eval v (b.mixP χ A B) = z*eval v (b.mixQ χ A B)) :
    eval v (b.mixQ χ A B) ≠ 0 := by
  have hh : eval v (b.P.map χ) * eval v (b.S.map χ) -
      eval v (b.Q.map χ) * eval v (b.R.map χ) ≠ 0 := by
    rw [←eval_mul,←eval_mul,←eval_sub,←Polynomial.map_mul,←Polynomial.map_mul,
      ←Polynomial.map_sub,b.det,locator,Polynomial.map_prod,eval_prod]
    exact prod_ne_zero_iff.mpr fun i _ => by
      rw [Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C]
      exact sub_ne_zero.mpr (hf i).symm
  intro hq
  rw [hq,mul_zero] at hv
  simp only [Duo.mixP,Duo.mixQ,eval_add,eval_mul] at hv hq
  have ha : eval v A = 0 := by
    apply mul_left_cancel₀ hh
    rw [mul_zero]
    linear_combination eval v (b.S.map χ) * hv - eval v (b.R.map χ) * hq
  have hb : eval v B = 0 := by
    apply mul_left_cancel₀ hh
    rw [mul_zero]
    linear_combination eval v (b.P.map χ) * hq - eval v (b.Q.map χ) * hv
  obtain ⟨x,y,he⟩ := h
  have he' := congrArg (eval v) he
  rw [eval_add,eval_mul,eval_mul,ha,hb,mul_zero,mul_zero,zero_add,eval_one] at he'
  exact zero_ne_one he'
end Dew71
end
end

/- AtlasDewOriginValue71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 3) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 3)}
  {n a k x s : ℕ} {w : Fin 3 → ℕ} {r : Rate} {u : E} {ι : K →+* E}
variable {f : Family} {b : f.Basis}
variable {χ : K →+* F} {z v : F} {P Q A B : Polynomial F}
namespace Reconstruction
variable (h : Reconstruction φ b ι u M d n x)
def num := b.mixP ((baseMap φ).comp ι) h.A h.B
def den := b.mixQ ((baseMap φ).comp ι) h.A h.B
theorem normalizer : h.pair.A.leadingCoeff⁻¹ ≠ 0 :=
  inv_ne_zero (leadingCoeff_ne_zero.mpr h.pair.nonzeroA)
theorem coprime : IsCoprime h.A h.B :=
  back_coprime h.pair.gcd _ _ h.normalizer
theorem neA : h.A ≠ 0 := back_ne _ _ h.normalizer h.pair.nonzeroA
theorem neB : h.B ≠ 0 := back_ne _ _ h.normalizer h.pair.nonzeroB
theorem value (hf : ∀ i, nodeAt ι u i ≠ 0) (hn : 0 < n) :
    eval (baseMap φ u) h.num = φ (MvPolynomial.X M.value)*eval (baseMap φ u) h.den := by
  have hh := b.source_generic ι u hf (φ:=φ)
    (ρ:=baseMap φ) (G:=M.flow d) (fun _ => rfl) h.orbit.denom
    (by rw [Motion.flow];exact h.moving) hn
  obtain ⟨G,hG⟩ := h.pair.contact
  have hc := congrArg (eval (0:F)) hG
  unfold row at hc
  rw [eval_add,eval_mul,eval_mul,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul,
    hh.left,hh.right] at hc
  change (eval 0 ((translate ι u b.P).map (baseMap φ)) -
    φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.Q).map (baseMap φ))) * eval 0 h.pair.A +
    (eval 0 ((translate ι u b.R).map (baseMap φ)) -
    φ (MvPolynomial.X M.value)*eval 0 ((translate ι u b.S).map (baseMap φ))) * eval 0 h.pair.B = 0 at hc
  simp only [shifted_value] at hc
  simp only [num,den,Duo.mixP,Duo.mixQ,eval_add,eval_mul,A,B,back_value]
  linear_combination h.pair.A.leadingCoeff⁻¹ * hc
theorem unit (hf : ∀ i, nodeAt ι u i ≠ 0) (hn : 0 < n) :
    eval (baseMap φ u) h.den ≠ 0 := by
  apply mix_unit _ h.coprime _ (h.value hf hn)
  intro i he
  apply hf i
  exact sub_eq_zero.mpr ((baseMap φ).injective he)
theorem constMap (hc : ∀ a,d (ι a) = 0) :
    ∀ a,h.deriv (((baseMap φ).comp ι) a) = 0 := by
  intro a
  have he : h.deriv (baseMap φ (ι a)) = baseMap φ (d (ι a)) := h.orbit.base _
  rw [RingHom.comp_apply,he,hc,map_zero]
theorem constants (hc : ∀ a,d (ι a) = 0) (hu : d u = 1) :
    coeffDer h.deriv h.num = 0 ∧ coeffDer h.deriv h.den = 0 := by
  obtain ⟨ha,hb⟩ := h.fixed hu
  constructor <;> simp only [num,den,Duo.mixP,Duo.mixQ,map_add,Derivation.leibniz,ha,hb,
    coeffDer_map _ (h.constMap hc),smul_zero,zero_add]
end Reconstruction
end Dew71
end
end

/- AtlasDewPhysical71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 3) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 3)}
  {n a k x s : ℕ} {w : Fin 3 → ℕ} {r : Rate} {u : E} {ι : K →+* E}
variable {f : Family} {b : f.Basis}
variable {χ : K →+* F} {z v : F} {P Q A B : Polynomial F}
structure Physical (δ : Derivation ℤ F F) (v z : F) (P Q : Polynomial F) : Prop where
  deriv : δ v = 1
  left : coeffDer δ P = 0
  right : coeffDer δ Q = 0
  live : eval v Q ≠ 0
  value : eval v P = z * eval v Q
  num : P.natDegree ≤ 242912
  den : Q.natDegree ≤ 106531
namespace Reconstruction
variable (h : Reconstruction φ b ι u M d n x)
theorem pair_deg :
    h.A.natDegree = h.pair.A.natDegree ∧ h.B.natDegree = h.pair.B.natDegree :=
  ⟨back_degree _ _ h.normalizer _,back_degree _ _ h.normalizer _⟩
theorem fit (hx : x ≤ 2*f.gap) : Fit (94562+2*f.gap) (178353+f.gap+2*f.gap) h.num h.den := by
  let g := b.lift ((baseMap φ).comp ι)
  apply g.fitL.combine g.fitR h.A h.B
  · change b.a + h.A.natDegree ≤ _
    rw [h.pair_deg.1]
    have := b.leftSize
    have := h.pair.capA
    have := h.upper
    omega
  · change b.b + h.B.natDegree ≤ _
    rw [h.pair_deg.2]
    have := b.rightSize
    have := h.pair.capB
    have := h.upper
    omega
theorem physical (hc : ∀ a,d (ι a) = 0) (hu : d u = 1)
    (hf : ∀ i, nodeAt ι u i ≠ 0) (hn : 0 < n) (hx : x ≤ 2*f.gap) :
    Physical h.deriv (baseMap φ u) (φ (MvPolynomial.X M.value)) h.num h.den := by
  obtain ⟨ha,hb⟩ := h.constants hc hu
  have hq := h.unit hf hn
  have hz : h.den ≠ 0 := fun he => hq (by rw [he,eval_zero])
  have hh := (h.fit hx).den.resolve_left hz
  have := f.low
  have := f.high
  have hh' := (h.fit hx).num
  exact ⟨h.center hu,ha,hb,hq,h.value hf hn,by omega,by omega⟩
end Reconstruction
end Dew71
end
end

/- AtlasDewRawJet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Geometry Koala73.Protocol
open scoped Classical
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E}
  {φ : MvPolynomial (Fin 3) E →+* F} {δ : Derivation ℤ F F} {M : Motion E (Fin 3)}
  {n a k x s : ℕ} {w : Fin 3 → ℕ} {r : Rate} {u : E} {ι : K →+* E}
variable {f : Family} {b : f.Basis}
variable {χ : K →+* F} {z v : F} {P Q A B : Polynomial F}
variable {i j : ℕ}
def rawJet (P Q : Polynomial F) : ℕ → Polynomial F
  | 0 => P
  | i+1 => Q * derivative (rawJet P Q i) - C (i+1:F) * derivative Q * rawJet P Q i
theorem const_derivative (h : coeffDer δ P = 0) :
    coeffDer δ (derivative P) = 0 := by
  ext i
  have h' : δ (P.coeff (i+1)) = 0 := by rw [←coeffDer_coeff,h,coeff_zero]
  rw [coeffDer_coeff,coeff_derivative,Derivation.leibniz,h']
  simp
theorem const_eval (hv : δ v = 1) (h : coeffDer δ P = 0) :
    δ (eval v P) = eval v (derivative P) := by
  have hh := congrArg (fun q : Polynomial F => q.coeff 0) (translate_sweep hv P)
  rw [sweep_coeff,taylor_coeff_zero,Nat.cast_zero,zero_add,one_mul,
    taylor_coeff_one,h] at hh
  simpa using sub_eq_zero.mp (show δ (eval v P) - eval v (derivative P) = 0 by simpa using hh)
theorem rawJet_fixed (hP : coeffDer δ P = 0) (hQ : coeffDer δ Q = 0) (i : ℕ) :
    coeffDer δ (rawJet P Q i) = 0 := by
  induction i with
  | zero => exact hP
  | succ i ih =>
    rw [rawJet,map_sub,Derivation.leibniz,Derivation.leibniz,Derivation.leibniz,
      hQ,const_derivative ih,ih,const_derivative hQ,coeffDer_C]
    simp
theorem rawJet_degree (hp : P.natDegree ≤ 242912) (hq : Q.natDegree ≤ 106531)
    (i : ℕ) : (rawJet P Q i).natDegree ≤ 136531 + (i+1)*106531 := by
  induction i with
  | zero => exact hp.trans (by decide)
  | succ i ih =>
    rw [rawJet,Nat.succ_mul]
    apply (natDegree_sub_le ..).trans
    have hd := natDegree_derivative_le (rawJet P Q i)
    have he := natDegree_derivative_le Q
    apply max_le
    · exact (natDegree_mul_le ..).trans (by omega)
    · exact (natDegree_mul_le ..).trans ((Nat.add_le_add_right (natDegree_C_mul_le ..) _).trans
        (by omega))
theorem rawJet_value (h : Physical δ v z P Q) (i : ℕ) :
    eval v (rawJet P Q i) = (δ^[i] z) * (eval v Q)^(i+1) := by
  induction i with
  | zero => rw [rawJet,pow_one,Function.iterate_zero_apply,h.value]
  | succ i ih =>
    have he := congrArg δ ih
    rw [const_eval h.deriv (rawJet_fixed h.left h.right i),Derivation.leibniz,
      Derivation.leibniz_pow,const_eval h.deriv h.right,smul_eq_mul,nsmul_eq_mul,
      smul_eq_mul,smul_eq_mul,Nat.succ_sub_one] at he
    rw [rawJet,eval_sub,eval_mul,eval_mul,eval_mul,eval_C,he,ih,Function.iterate_succ_apply']
    push_cast
    ring
end Dew71
end
end

/- AtlasDewFreshJet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F} {a b : H}
  {σ : Type} {φ : MvPolynomial σ E →+* F} {ψ : MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
def newJet (H : Type) [Field H] [Algebra (Polynomial F) H]
    (P Q : Polynomial F) (i : ℕ) :=
  algebraMap (Polynomial F) H (rawJet P Q i) / algebraMap (Polynomial F) H Q ^ (i+1)
theorem rawJet_map (ρ : F →+* H) (P Q : Polynomial F) (i : ℕ) :
    (rawJet P Q i).map ρ = rawJet (P.map ρ) (Q.map ρ) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [rawJet,rawJet,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_mul,
      Polynomial.map_mul,map_C,map_add,map_one,map_natCast,←derivative_map,←derivative_map,ih]
theorem fresh_eval (P : Polynomial F) :
    eval (κ Polynomial.X) (P.map (lifted H)) = κ P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.map_add,eval_add,hp,hq,map_add]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,Polynomial.map_mul,map_C,Polynomial.map_pow,
      map_X,eval_mul,eval_C,eval_X_pow,map_mul,map_pow]
    rfl
theorem Physical.new_live (h : Physical δ₀ v x P Q) : κ Q ≠ 0 :=
  (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun he =>
    h.live (by rw [he,eval_zero])
theorem Physical.fresh_trajectory (h : Physical δ₀ v x P Q) (hd : NaturalDeriv F δ) :
    Physical δ (κ Polynomial.X) (κ P / κ Q) (P.map (lifted H)) (Q.map (lifted H)) := by
  refine ⟨hd.var,coeffDer_map _ hd.constant _,coeffDer_map _ hd.constant _,
    ?_,?_,(natDegree_map_le ..).trans h.num,(natDegree_map_le ..).trans h.den⟩
  · rw [fresh_eval]
    exact h.new_live
  · rw [fresh_eval,fresh_eval,div_mul_cancel₀ _ h.new_live]
theorem Physical.new_value (h : Physical δ₀ v x P Q) (hd : NaturalDeriv F δ) (i : ℕ) :
    newJet H P Q i = δ^[i] (κ P / κ Q) := by
  have hh := rawJet_value (h.fresh_trajectory hd) i
  rw [←rawJet_map,fresh_eval,fresh_eval] at hh
  exact (div_eq_iff (pow_ne_zero _ h.new_live)).mpr hh
theorem Physical.same_jet (h : Physical δ₀ v x P Q) (i : ℕ) :
    Same v (δ₀^[i] x) (newJet H P Q i) := by
  refine ⟨rawJet P Q i,Q^(i+1),?_,?_,?_⟩
  · rw [eval_pow]
    exact pow_ne_zero _ h.live
  · rw [eval_pow]
    exact rawJet_value h i
  · rw [newJet,map_pow,div_mul_cancel₀ _ (pow_ne_zero _ h.new_live)]
end Dew71
end
end

/- AtlasDewClearing71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F} {a b : H}
  {σ : Type} {φ : MvPolynomial σ E →+* F} {ψ : MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
variable {l t : ℕ}
def Cleared (δ₀ : Derivation ℤ F F) (v : F) (Q : Polynomial F) (n g : ℕ)
    (x : F) (a : H) :=
  ∃ R : Polynomial F, coeffDer δ₀ R = 0 ∧ R.natDegree ≤ g+n*106531 ∧
    eval v R = x*(eval v Q)^n ∧ κ R = a*(κ Q)^n
namespace Cleared
theorem mono (h : Cleared δ₀ v Q n i x a) (hi : i ≤ j) :
    Cleared δ₀ v Q n j x a := by
  obtain ⟨R,hR,hg,hx,ha⟩ := h
  exact ⟨R,hR,by omega,hx,ha⟩
theorem one : Cleared δ₀ v Q 0 0 1 (1:H) := ⟨1,by simp,by simp,by simp,by simp⟩
theorem zero : Cleared δ₀ v Q n i 0 (0:H) := ⟨0,by simp,by simp,by simp,by simp⟩
theorem mul (h : Cleared δ₀ v Q n i x a) (g : Cleared δ₀ v Q m j y b) :
    Cleared δ₀ v Q (n+m) (i+j) (x*y) (a*b) := by
  obtain ⟨R,hR,hg,hx,ha⟩ := h
  obtain ⟨S,hS,hs,hy,hb⟩ := g
  refine ⟨R*S,by rw [Derivation.leibniz,hR,hS,smul_zero,smul_zero,zero_add],
    (natDegree_mul_le ..).trans (by rw [add_mul];omega),?_,?_⟩
  · rw [eval_mul,hx,hy,pow_add,mul_mul_mul_comm]
  · rw [map_mul,ha,hb,pow_add,mul_mul_mul_comm]
theorem add (h : Cleared δ₀ v Q n i x a) (g : Cleared δ₀ v Q n i y b) :
    Cleared δ₀ v Q n i (x+y) (a+b) := by
  obtain ⟨R,hR,hg,hx,ha⟩ := h
  obtain ⟨S,hS,hs,hy,hb⟩ := g
  refine ⟨R+S,by rw [map_add,hR,hS,zero_add],natDegree_add_le_of_degree_le hg hs,?_,?_⟩
  · rw [eval_add,hx,hy,add_mul]
  · rw [map_add,ha,hb,add_mul]
theorem pad (h : Cleared δ₀ v Q n i x a) (hn : n ≤ m)
    (hQ : coeffDer δ₀ Q = 0) (hd : Q.natDegree ≤ 106531) :
    Cleared δ₀ v Q m i x a := by
  have hu : Cleared δ₀ v Q 1 0 1 (1:H) := ⟨Q,hQ,by omega,by simp,by simp⟩
  induction hn with
  | refl => exact h
  | step _ ih => simpa using ih.mul hu
theorem pow (h : Cleared δ₀ v Q n i x a) (l : ℕ) :
    Cleared δ₀ v Q (l*n) (l*i) (x^l) (a^l) := by
  induction l with
  | zero => rw [zero_mul,zero_mul,pow_zero,pow_zero];exact one
  | succ l ih => rw [Nat.succ_mul,Nat.succ_mul,pow_succ,pow_succ];exact ih.mul h
theorem prod {s : Finset σ} {X₀ : σ → F} {X₁ : σ → H} {r g : σ → ℕ}
    (h : ∀ i ∈ s,Cleared δ₀ v Q (r i) (g i) (X₀ i) (X₁ i)) :
    Cleared δ₀ v Q (∑ i ∈ s,r i) (∑ i ∈ s,g i) (∏ i ∈ s,X₀ i) (∏ i ∈ s,X₁ i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (one (δ₀:=δ₀) (v:=v) (Q:=Q) (H:=H))
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi,prod_insert hi,prod_insert hi]
    exact (h _ (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))
theorem sum {s : Finset σ} {X₀ : σ → F} {X₁ : σ → H}
    (h : ∀ i ∈ s,Cleared δ₀ v Q n j (X₀ i) (X₁ i)) :
    Cleared δ₀ v Q n j (∑ i ∈ s,X₀ i) (∑ i ∈ s,X₁ i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact zero
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))
end Cleared
end Dew71
end
end

/- AtlasDewClearTerms71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F} {a b : H}
  {σ : Type} {φ : MvPolynomial σ E →+* F} {ψ : MvPolynomial σ E →+* H}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
variable {r : σ → ℕ} {N g : ℕ}
theorem Physical.jet_cleared (h : Physical δ₀ v x P Q) (i : ℕ) :
    Cleared δ₀ v Q (i+1) 136531 (δ₀^[i] x) (newJet H P Q i) :=
  ⟨rawJet P Q i,rawJet_fixed h.left h.right _,rawJet_degree h.num h.den _,
    rawJet_value h _,(div_mul_cancel₀ _ (pow_ne_zero _ h.new_live)).symm⟩
theorem Cleared.continue_value (h : Cleared δ₀ v Q N g x a)
    (hv : δ₀ v = 1) (hq : Q ≠ 0) (hn : ∀ i < g+N*106531,(i+1:F) ≠ 0)
    (hx : x = 0) : a = 0 := by
  obtain ⟨R,hR,hd,he,ha⟩ := h
  rw [hx,zero_mul] at he
  rw [const_zero hv hR (fun i hi => hn i (hi.trans_le hd)) he,map_zero] at ha
  exact (mul_eq_zero.mp ha.symm).resolve_right
    (pow_ne_zero _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr hq))
theorem clear_product [Fintype σ]
    (hc : ∀ j,Cleared δ₀ v Q (r j+1) 136531
      (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j))) (a : σ →₀ ℕ) :
    Cleared δ₀ v Q (a.degree+Finsupp.weight r a) (136531*a.degree)
      (φ (∏ j,MvPolynomial.X j ^ a j)) (ψ (∏ j,MvPolynomial.X j ^ a j)) := by
  rw [map_prod,map_prod]
  simp_rw [map_pow]
  have h := Cleared.prod (s:=univ) (fun j _ => (hc j).pow (a j))
  have he : a.degree = ∑ j,a j := by
    rw [Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum]
    simp
  rw [Finsupp.weight_eq_sum,he]
  simp only [mul_add,mul_one,sum_add_distrib,←sum_mul] at h
  rw [add_comm,mul_comm 136531]
  exact h
def Height (t g : ℕ) (R : MvPolynomial σ (Polynomial k)) :=
  ∀ a ∈ R.support, (R.coeff a).natDegree+t*a.degree ≤ g
def Sheet (r : σ → ℕ) (N g : ℕ) (R : MvPolynomial σ (Polynomial k)) :=
  Height 136531 g R ∧ ∀ a ∈ R.support, a.degree+Finsupp.weight r a ≤ N
theorem clear_terms [Fintype σ] {R : MvPolynomial σ (Polynomial k)}
    (hc : ∀ p : Polynomial k,Cleared δ₀ v Q 0 p.natDegree
      (φ (MvPolynomial.C (ν p))) (ψ (MvPolynomial.C (ν p))))
    (hv : ∀ j,Cleared δ₀ v Q (r j+1) 136531
      (φ (MvPolynomial.X j)) (ψ (MvPolynomial.X j)))
    (hQ : coeffDer δ₀ Q = 0) (hd : Q.natDegree ≤ 106531)
    (h : Sheet r N g R) :
    Cleared δ₀ v Q N g (φ (MvPolynomial.map ν R)) (ψ (MvPolynomial.map ν R)) := by
  rw [MvPolynomial.as_sum R,map_sum,map_sum,map_sum]
  refine Cleared.sum fun a ha => ?_
  rw [MvPolynomial.map_monomial,MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),
    map_mul,map_mul]
  have he := (hc (R.coeff a)).mul (clear_product hv a)
  rw [zero_add] at he
  exact (he.mono (h.1 a ha)).pad (h.2 a ha) hQ hd
end Dew71
end
end

/- AtlasDewNewPoint71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s : ℕ}
def newPoint (E H : Type) [Field E] [Field H] [Algebra (Polynomial F) H] [Algebra E H]
    (P Q : Polynomial F) : MvPolynomial Coord E →ₐ[E] H :=
  MvPolynomial.aeval (fun i : Coord => newJet H P Q i)
structure OldPoint (k : Type) [Field k] [Algebra k F] [Algebra (Polynomial k) E]
    (φ : MvPolynomial Coord E →+* F) (δ₀ : Derivation ℤ F F) (P Q : Polynomial F) : Prop where
  old : Physical δ₀ (baseMap φ (algebraMap (Polynomial k) E Polynomial.X))
    (φ (MvPolynomial.X 0)) P Q
  scale : ∀ a : k, baseMap φ (lifted E a) = algebraMap k F a
  fixed : ∀ a : k, δ₀ (algebraMap k F a) = 0
  jets : ∀ i : Coord, φ (MvPolynomial.X i) = δ₀^[i.val] (φ (MvPolynomial.X 0))
variable [Algebra E H] [Algebra k F]
variable (h : OldPoint k φ δ₀ P Q) (hf : Fresh k F E H)
theorem newPoint_var (P Q : Polynomial F) (i : Coord) :
    newPoint E H P Q (MvPolynomial.X i) = newJet H P Q i := by
  rw [newPoint,MvPolynomial.aeval_X]
include h hf in
theorem OldPoint.specialize :
    RingHom.ker (newPoint E H P Q).toRingHom ≤ RingHom.ker φ := by
  refine same_prime (v:=baseMap φ (ν Polynomial.X)) (fun a => ?_) (fun i => ?_)
  · change Same _ _ (newPoint E H P Q (MvPolynomial.C a))
    rw [show newPoint E H P Q (MvPolynomial.C a) = algebraMap E H a from
      (newPoint E H P Q).commutes _]
    exact hf.same (baseMap φ) h.scale a
  · change Same _ _ (newPoint E H P Q (MvPolynomial.X i))
    rw [h.jets i,newPoint_var]
    exact h.old.same_jet i
include h hf in
theorem OldPoint.lift (R : MvPolynomial Coord (Polynomial k))
    (hR : Sheet Fin.val N g R) (hs : φ (MvPolynomial.map ν R) = 0)
    (hn : ∀ i < g+N*106531,(i+1:F) ≠ 0) :
    newPoint E H P Q (MvPolynomial.map ν R) = 0 := by
  have hq : Q ≠ 0 := fun hh => h.old.live (by rw [hh,eval_zero])
  refine Cleared.continue_value (clear_terms (φ:=φ)
    (ψ:=(newPoint E H P Q).toRingHom) ?_ ?_ h.old.right h.old.den hR)
    h.old.deriv hq hn hs
  · intro p
    refine ⟨p.map (algebraMap k F),coeffDer_map _ h.fixed _,?_,?_,?_⟩
    · exact (natDegree_map_le ..).trans (by omega)
    · rw [pow_zero,mul_one,same_map (baseMap φ) h.scale]
      rfl
    · rw [pow_zero,mul_one,←hf]
      exact ((newPoint E H P Q).commutes _).symm
  · intro j
    change Cleared _ _ _ _ _ _ (newPoint E H P Q (MvPolynomial.X j))
    rw [h.jets j,newPoint_var]
    exact h.old.jet_cleared _
end Dew71
end
end

/- AtlasDewJetOrbit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s : ℕ}
variable {R : MvPolynomial Coord E}
theorem scalar_next (d : Derivation ℤ E E) (R : MvPolynomial Coord E)
    (i : Coord) (hi : i < 2) :
    (scalarMotion d R).v i = (scalarMotion d R).D * MvPolynomial.X ⟨i.val+1,by omega⟩ := by
  simp only [scalarMotion,Implicit.motion,Implicit.W,ite_eq_right hi.ne,sub_zero,after,
    dite_eq_left hi,mul_assoc]
theorem Orbit.lower (h : Orbit φ (scalarMotion d R) d δ₀) :
    ∀ i : Coord,φ (MvPolynomial.X i) = δ₀^[i.val] (φ (MvPolynomial.X 0)) := by
  have he (i : Coord) (hi : i < 2) :
      φ (MvPolynomial.X ⟨i.val+1,by omega⟩) = δ₀ (φ (MvPolynomial.X i)) := by
    have hh := h.coeff (MvPolynomial.X i)
    rw [Motion.differential,dr_X,scalar_next _ _ i hi,map_mul] at hh
    exact mul_left_cancel₀ h.denom hh
  intro i
  fin_cases i
  · rfl
  · exact he 0 (by decide)
  · exact (he 1 (by decide)).trans (congrArg δ₀ (he 0 (by decide)))
theorem last_velocity (hd : ∀ c,δ (ψ (C c)) = ψ (C (d c)))
    (hv : ∀ i : Coord, i < 2 → ψ (M.v i) = ψ M.D * δ (ψ (MvPolynomial.X i)))
    (R : MvPolynomial Coord E) :
    ψ (M.differential d R) - ψ M.D*δ (ψ R) =
      (ψ (M.v 2) - ψ M.D*δ (ψ (MvPolynomial.X 2)))*ψ (pderiv 2 R) := by
  induction R using MvPolynomial.induction_on with
  | C c => rw [Motion.differential,dr_C,map_mul,hd,pderiv_C,map_zero,mul_zero,sub_self]
  | add p q hp hq =>
    simp only [map_add]
    linear_combination hp + hq
  | mul_X p i hp =>
    have hi : ψ (M.differential d (MvPolynomial.X i)) - ψ M.D*δ (ψ (MvPolynomial.X i)) =
        (ψ (M.v 2) - ψ M.D*δ (ψ (MvPolynomial.X 2)))*ψ (pderiv 2 (MvPolynomial.X i)) := by
      rw [Motion.differential,dr_X]
      by_cases he : i=2
      · subst i; rw [pderiv_X_self,map_one,mul_one]
      rw [pderiv_X_of_ne he,map_zero,mul_zero,hv i (by omega),sub_self]
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul]
    linear_combination ψ p * hi + ψ (MvPolynomial.X i) * hp
theorem orbit_last (hd : ∀ c,δ (ψ (C c)) = ψ (C (d c)))
    (hv : ∀ i : Coord, i < 2 → ψ (M.v i) = ψ M.D * δ (ψ (MvPolynomial.X i)))
    (hq : ψ R = 0) (hp : ψ (pderiv 2 R) ≠ 0) (hM : M.differential d R = 0)
    (hD : ψ M.D ≠ 0) (hr : M.differential d M.D = M.D*M.R) : Orbit ψ M d δ := by
  have hh := last_velocity hd hv R
  rw [hq,hM,map_zero,map_zero,mul_zero,sub_zero] at hh
  have he := (mul_eq_zero.mp hh.symm).resolve_right hp
  have h (p : MvPolynomial Coord E) := last_velocity hd hv p
  have ha (p : MvPolynomial Coord E) : ψ (M.differential d p) = ψ M.D * δ (ψ p) := by
    apply sub_eq_zero.mp
    rw [h,he,zero_mul]
  refine ⟨ha,hD,mul_left_cancel₀ hD ?_⟩
  rw [←ha,hr,map_mul]
end Dew71
end
end

/- AtlasDewNewOrbit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ} {x y : F}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s : ℕ}
variable {R : MvPolynomial Coord E}
variable [Algebra k F] [Algebra E H]
theorem OldPoint.orbit (h : OldPoint k φ δ₀ P Q)
    (hf : Fresh k F E H) (he : NaturalDeriv k d) (hd : NaturalDeriv F δ)
    (hR : newPoint E H P Q R = 0) (hs : φ (pderiv 2 R) ≠ 0) :
    Orbit (newPoint E H P Q).toRingHom (scalarMotion d R) d δ := by
  let g := newPoint E H P Q
  have hp : g (pderiv 2 R) ≠ 0 := fun h' => hs (h.specialize hf h')
  have hD : g (scalarMotion d R).D ≠ 0 := by
    change g (pderiv 2 R*pderiv 2 R) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hp hp
  refine orbit_last ?_ ?_ hR hp (scalar_fixed ..) hD (scalar_rate ..)
  · intro c
    change δ (g (C c)) = g (C (d c))
    have hc (a : E) : g (C a) = algebraMap E H a := g.commutes a
    rw [hc,hc,hf.deriv he hd]
  · intro i hi
    change g ((scalarMotion d R).v i) = g (scalarMotion d R).D*δ (g (MvPolynomial.X i))
    rw [scalar_next _ _ i hi,map_mul]
    congr 1
    unfold g
    rw [newPoint_var,newPoint_var,h.old.new_value hd,h.old.new_value hd]
    exact Function.iterate_succ_apply' _ _ _
theorem Reconstruction.old (h : Reconstruction φ b ι (ν Polynomial.X)
    (scalarMotion d R) d n s) (he : NaturalDeriv k d)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hc' : ∀ a,d (ι a) = 0) (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0)
    (hn : 0 < n) (hs : s ≤ 2*f.gap) :
    OldPoint k φ h.deriv h.num h.den := by
  refine ⟨h.physical hc' he.var hf hn hs,hc,?_,h.orbit.lower⟩
  intro c
  have hd : h.deriv (baseMap φ (lifted E c)) =
      baseMap φ (d (lifted E c)) := h.orbit.base _
  rw [←hc,hd,he.constant,map_zero]
end Dew71
end
end
end AgMerge_Frost088

section AgMerge_Frost089
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewStaticPair71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
structure FixedPair (δ : Derivation ℤ H H) (b : f.Basis) (A B : Polynomial H) (y : ℕ) : Prop where
  neA : A ≠ 0
  neB : B ≠ 0
  coprime : IsCoprime A B
  capA : A.natDegree ≤ y+b.d
  capB : B.natDegree+b.d ≤ y
  full : A.natDegree = y+b.d ∨ B.natDegree+b.d = y
  left : coeffDer δ A = 0
  right : coeffDer δ B = 0
theorem Reconstruction.mapped_pair (h : Reconstruction φ b ι u M d n s)
    (hd : NaturalDeriv F δ) :
    FixedPair δ b (h.A.map (lifted H)) (h.B.map (lifted H)) h.size := by
  let ρ : Polynomial F →+* Polynomial H := mapRingHom (lifted H)
  have ha : (h.A.map (lifted H)).natDegree = h.pair.A.natDegree :=
    (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.A).trans h.pair_deg.1
  have hb : (h.B.map (lifted H)).natDegree = h.pair.B.natDegree :=
    (natDegree_map_eq_of_injective (lifted H (F:=F)).injective h.B).trans h.pair_deg.2
  exact ⟨(Polynomial.map_ne_zero h.neA), (Polynomial.map_ne_zero h.neB),
    h.coprime.map ρ,ha.trans_le h.pair.capA,by rw [hb];exact h.pair.capB,
    by rw [ha,hb];exact h.pair.full,
    coeffDer_map _ hd.constant _,coeffDer_map _ hd.constant _⟩
theorem FixedPair.candidate (h : FixedPair δ b A B y)
    (r : Orbit ψ M d δ)
    (hc : ∀ a, d (ι a) = 0) (hu : d u = 1)
    (hchar : ∀ i, i+1 < n → (i+1:E) ≠ 0)
    (hf : ∀ i,nodeAt ι u i ≠ 0)
    (hm : ∀ a, ψ (MvPolynomial.X M.value) ≠ baseMap ψ a)
    (hn : 0 < n)
    (he : eval (baseMap ψ u) (b.mixP ((baseMap ψ).comp ι) A B) =
      ψ (MvPolynomial.X M.value)*eval (baseMap ψ u) (b.mixQ ((baseMap ψ).comp ι) A B)) :
    ∃ p : ProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
      p.A = taylor (baseMap ψ u) A ∧ p.B = taylor (baseMap ψ u) B := by
  let T := taylorAlgHom (baseMap ψ u)
  have hd : δ (baseMap ψ u) = 1 := by
    have h' : δ (baseMap ψ u) = baseMap ψ (d u) := r.base _
    rw [h',hu,map_one]
  have hi : Function.Injective T := (taylorEquiv _).injective
  have hT (P : Polynomial H) : (T P).natDegree = P.natDegree := natDegree_taylor ..
  refine ⟨⟨T A,T B,(map_ne_zero_iff _ hi).mpr h.neA,(map_ne_zero_iff _ hi).mpr h.neB,
    h.coprime.map T.toRingHom,(hT _).trans_le h.capA,
    by rw [hT];exact h.capB,by rw [hT,hT];exact h.full,?_⟩,rfl,rfl⟩
  have horizontal (P : Polynomial H) (hP : coeffDer δ P = 0) :
      Horizontal δ (n-1) (T P) := by
    apply Horizontal.of_zero
    change sweep δ (taylor _ P) = 0
    rw [translate_sweep hd,hP,map_zero]
  have hh := ((r.horizontal_row hc hu hchar b.P b.Q).mul (horizontal _ h.left)).add
    ((r.horizontal_row hc hu hchar b.R b.S).mul (horizontal _ h.right))
  have hl : ∀ i < n-1,(i+1:H) ≠ 0 := by
    intro i hi
    simpa only [map_add,map_natCast,map_one] using
      (map_ne_zero_iff (baseMap ψ) (baseMap ψ).injective).mpr (hchar i (by omega))
  have h₀ := b.source_generic ι u hf (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) r.denom (by rw [Motion.flow];exact hm) hn
  have hc' := hh.extend_order
  rw [Nat.sub_add_cancel hn] at hc'
  refine hc' ?_ hl
  unfold row
  rw [coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_mul,h₀.left,h₀.right]
  have ht (P : Polynomial H) : eval 0 (T P) = eval (baseMap ψ u) P := by
    change eval _ (taylor _ _) = _
    rw [taylor_eval,zero_add]
  have hP : eval 0 ((b.shift ι u).P.map (baseMap ψ)) =
      eval (baseMap ψ u) (b.P.map ((baseMap ψ).comp ι)) := shifted_value (baseMap ψ) ι u b.P
  have hQ : eval 0 ((b.shift ι u).Q.map (baseMap ψ)) =
      eval (baseMap ψ u) (b.Q.map ((baseMap ψ).comp ι)) := shifted_value (baseMap ψ) ι u b.Q
  have hR : eval 0 ((b.shift ι u).R.map (baseMap ψ)) =
      eval (baseMap ψ u) (b.R.map ((baseMap ψ).comp ι)) := shifted_value (baseMap ψ) ι u b.R
  have hS : eval 0 ((b.shift ι u).S.map (baseMap ψ)) =
      eval (baseMap ψ u) (b.S.map ((baseMap ψ).comp ι)) := shifted_value (baseMap ψ) ι u b.S
  simp only [ht,Motion.flow,hP,hQ,hR,hS]
  simp only [Duo.mixP,Duo.mixQ,eval_add,eval_mul] at he
  linear_combination he
end Dew71
end
end

/- AtlasDewContinued71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
structure Continued (ψ : MvPolynomial Coord E →+* H) (b : f.Basis)
    (ι : K →+* E) (u : E) (M : Motion E Coord) (d : Derivation ℤ E E)
    (A B : Polynomial H) (y n : ℕ) : Prop where
  denom : ψ M.D ≠ 0
  moving : ∀ a, ψ (MvPolynomial.X M.value) ≠ baseMap ψ a
  fresh : ∀ i,nodeAt ι u i ≠ 0
  pair : ∃ p : ProjectivePair ψ b ι u (unwind ψ M.D (M.flow d) n) y n,
      p.A = taylor (baseMap ψ u) A ∧ p.B = taylor (baseMap ψ u) B
theorem Continued.block [Infinite E] (g : Continued ψ b ι u M d A B y n)
    (hr : r.Valid b.d) (hk : l = 1000000)
    (hx : y < r.x) (hn : 2*r.x+l ≤ n) (hs : M.Small W s) :
    ∃ v : H, v ≠ 0 ∧ ∀ (a : Fin l → Bool) (j : Fin l → ℕ),
      Fits ψ W (l*(65000*s)) (v * ∏ i,(if a i then A else B).coeff (j i)) := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd : b.d ≤ y := (Nat.le_add_left ..).trans p.capB
  have hk' : 0 < l := by omega
  have hm : 2*y+l ≤ n := by omega
  let e : (Fin (2*y+l) ⊕ Fin l) ≃ Col (y+b.d+l) (y-b.d+l) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sum,Fintype.card_sum]
                              simp only [Fintype.card_fin];omega)
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  let J := Classical.choice (p.common hh.coeff hh.presents hh.liveL
    rfl (by omega) rfl hm hm hk' e)
  have hc := b.source_budget (G:=M.flow d) (n:=n) ι u hs.denom (fun _ _ => hs.flow d _)
  obtain ⟨v,hv,he⟩ := J.back hc hs.denom rfl (by omega) rfl hd hm u one_ne_zero
  refine ⟨v,hv,fun a j => ?_⟩
  obtain ⟨Q,hQ,hq⟩ := he a j
  simp only [hA,hB,back,taylor_taylor,neg_add_cancel,taylor_zero,map_one,one_mul] at hq
  exact ⟨Q,hQ.mono (hr.block hk hd hx _),hq⟩
end Dew71
end
end

/- AtlasDewContinueCheck71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
theorem Primitive.singular {V W : Polynomial H} (p : Primitive V W t y n)
    (hy : y < s) (hn : 2*s ≤ n) :
    (square V W (s+t) (s-t)).det = 0 := by
  have hb := p.capB
  let v := Sum.elim (toFn (s+t) p.A) (toFn (s-t) p.B)
  have ha : leftPoly v = p.A :=
    ofFn_comp_toFn_eq_id_of_natDegree_lt (p.capA.trans_lt (Nat.add_lt_add_right hy _))
  have hh : rightPoly v = p.B :=
    ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega : p.B.natDegree < s-t)
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,?_,?_⟩
  · intro hv
    rw [hv] at ha
    exact p.nonzeroA (by simpa [leftPoly] using ha.symm)
  rw [square_kernel,ha,hh]
  exact dvd_trans (pow_dvd_pow _ (by omega)) p.contact
theorem Continued.singular (g : Continued ψ b ι u M d A B y n)
    (hy : y < s) (hn : 2*s ≤ n) :
    ψ (M.check d b ι u n s) = 0 := by
  obtain ⟨p,hA,hB⟩ := g.pair
  have hd := p.capB
  have hh := b.source_generic ι u g.fresh (φ:=ψ) (ρ:=baseMap ψ) (G:=M.flow d)
    (fun _ => rfl) g.denom (by rw [Motion.flow];exact g.moving) (by omega : 0<n)
  exact (hh.presents.square_zero (by omega : s+b.d+(s-b.d) ≤ n)).mpr (p.singular hy hn)
end Dew71
end
end

/- AtlasDewTransport71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable [Algebra E H] [Algebra k F]
  {θ : MvPolynomial Coord E →ₐ[E] H} {κ₀ : K →+* k}
theorem base_is (θ : MvPolynomial Coord E →ₐ[E] H) :
    baseMap θ.toRingHom = algebraMap E H := RingHom.ext fun x => θ.commutes x
theorem Fresh.const_map (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀) :
    (algebraMap E H).comp ι = (lifted H).comp ((baseMap φ).comp ι) := by
  subst ι
  ext a
  change algebraMap E H (ν (C (κ₀ a))) = lifted H (baseMap φ (lifted E (κ₀ a)))
  rw [hc,h,map_C];rfl
theorem Fresh.mix (h : Fresh k F E H) (ρ : E →+* F)
    (hi : (algebraMap E H).comp ι = (lifted H).comp (ρ.comp ι))
    (R S : Polynomial K) (A B : Polynomial F) :
    eval (algebraMap E H (ν Polynomial.X))
      (R.map ((algebraMap E H).comp ι) * A.map (lifted H) +
       S.map ((algebraMap E H).comp ι) * B.map (lifted H)) =
      κ (R.map (ρ.comp ι)*A + S.map (ρ.comp ι)*B) := by
  rw [h,map_X,hi]
  conv_rhs => rw [←fresh_eval]
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_map]
theorem Reconstruction.fresh_value
    (g : Reconstruction φ b ι (ν Polynomial.X) M d n s)
    (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀)
    (hQ : κ g.den ≠ 0)
    (hθ : θ (MvPolynomial.X M.value) = κ g.num / κ g.den) :
    eval (baseMap θ.toRingHom (ν Polynomial.X))
      (b.mixP ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))) =
    θ.toRingHom (MvPolynomial.X M.value) *
      eval (baseMap θ.toRingHom (ν Polynomial.X))
      (b.mixQ ((baseMap θ.toRingHom).comp ι) (g.A.map (lifted H)) (g.B.map (lifted H))) := by
  rw [base_is,Duo.mixP,Duo.mixQ,h.mix _ (h.const_map hc hi),h.mix _ (h.const_map hc hi)]
  exact (div_mul_cancel₀ _ hQ).symm.trans (congrArg (· * κ g.den) hθ.symm)
theorem Reconstruction.continued
    (g : Reconstruction φ b ι (ν Polynomial.X) M d n s)
    (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀)
    (he : NaturalDeriv k d) (hd : NaturalDeriv F δ)
    (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0) (hn : 0 < n)
    (hchar : ∀ i,i+1 < n → (i+1:E) ≠ 0)
    (hor : Orbit θ.toRingHom M d δ)
    (hker : RingHom.ker θ.toRingHom ≤ RingHom.ker φ)
    (hθ : θ (MvPolynomial.X M.value) = κ g.num / κ g.den) :
    Continued θ.toRingHom b ι (ν Polynomial.X) M d
      (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n := by
  have hm (a : E) : θ.toRingHom (MvPolynomial.X M.value) ≠ baseMap θ.toRingHom a := by
    intro hh
    apply g.moving a
    have hr : MvPolynomial.X M.value-MvPolynomial.C a ∈ RingHom.ker θ.toRingHom := by
      rw [RingHom.mem_ker,map_sub]
      exact sub_eq_zero.mpr hh
    have hh' := RingHom.mem_ker.mp (hker hr)
    rw [map_sub] at hh'
    exact sub_eq_zero.mp hh'
  have hQ : κ g.den ≠ 0 :=
    (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr fun h' =>
      g.unit hf hn (by rw [h',eval_zero])
  have hι (a : K) : d (ι a) = 0 := by rw [hi,RingHom.comp_apply,he.constant]
  exact ⟨hor.denom,hm,hf,(g.mapped_pair hd).candidate hor hι he.var hchar hf hm hn
    (g.fresh_value h hc hi hQ hθ)⟩
end Dew71
end
end

/- AtlasDewStretch71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace Fresh
variable (h : Fresh E F L H)
include h in
theorem scalar (a : E) : lifted H (algebraMap E F a) = λ₀ (ν (C a)) := by
  rw [h,map_C]
  rfl
include h in
theorem span (s : Set F) :
    stretch L H (Submodule.span E s) = Submodule.span L (lifted H '' s) := by
  apply le_antisymm
  · rw [stretch,Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    change x ∈ Submodule.span E s at hx
    change lifted H x ∈ Submodule.span L (lifted H '' s)
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y,hy,rfl⟩
    | zero => rw [map_zero];exact zero_mem _
    | add _ _ _ _ hu hv => rw [map_add];exact add_mem hu hv
    | smul r y _ hy =>
      rw [Algebra.smul_def,map_mul,h.scalar,←Algebra.smul_def]
      exact Submodule.smul_mem _ _ hy
  · exact Submodule.span_mono (Set.image_mono (Submodule.subset_span (R:=E)))
include h in
theorem power (s : Set F) (n : ℕ) :
    stretch L H ((Submodule.span E s)^n) = (Submodule.span L (lifted H '' s))^n := by
  rw [Submodule.span_pow,Submodule.span_pow,h.span,Set.image_pow]
theorem basis [FiniteDimensional E V] :
    ∃ v : Fin (finrank E V) → F, LinearIndependent E v ∧
      Submodule.span E (Set.range v) = V := by
  let b := Module.finBasis E V
  refine ⟨V.subtype ∘ b,b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr V.subtype_injective),?_⟩
  rw [Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_subtype_top]
include h in
theorem rank [FiniteDimensional E V] :
    finrank L (stretch L H V) = finrank E V := by
  obtain ⟨v,hv,he⟩ := basis (V:=V)
  conv_lhs => rw [←he,h.span,←Set.range_comp,finrank_span_eq_card (h.independent hv),Fintype.card_fin]
include h in
theorem finite [FiniteDimensional E V] : FiniteDimensional L (stretch L H V) := by
  obtain ⟨v,hv,he⟩ := basis (V:=V)
  rw [←he,h.span]
  exact FiniteDimensional.span_of_finite L ((Set.finite_range v).image _)
end Fresh
end Dew71
end
end

/- AtlasDewFreshClear71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace Fresh
variable (h : Fresh E F L H)
include h in
theorem clear [Finite I] [FiniteDimensional E V] {v : I → H}
    (hv : ∀ i,v i ∈ stretch L H V) :
    ∃ d : L, d ≠ 0 ∧ ∃ p : I → Polynomial F,
      (∀ i l,(p i).coeff l ∈ V) ∧ (∀ i,κ (p i) = λ₀ d * v i) := by
  obtain ⟨w,hw,he⟩ := basis (V:=V)
  have h' (i : I) := (Submodule.mem_span_range_iff_exists_fun L).mp
    (show v i ∈ Submodule.span L (Set.range (lifted H ∘ w)) by
      rw [Set.range_comp,←h.span,he];exact hv i)
  choose c hc using h'
  obtain ⟨d,hd,p,hp⟩ := clear_scalar (E:=E) (Function.uncurry c)
  refine ⟨ν d,hd,fun i => ∑ j, (p (i,j)).map (algebraMap E F)*C (w j),
    fun i l => ?_,fun i => ?_⟩
  · rw [finsetSum_coeff]
    refine V.sum_mem fun j _ => ?_
    rw [coeff_mul_C,coeff_map,←Algebra.smul_def]
    exact V.smul_mem _ (by rw [←he];exact Submodule.subset_span ⟨_,rfl⟩)
  · rw [map_sum,←hc i,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul,←h,hp,map_mul,mul_assoc,Algebra.smul_def]
    rfl
include h in
theorem polynomial_mem {p : Polynomial F} (hp : ∀ i,p.coeff i ∈ V) :
    κ p ∈ stretch L H V := by
  have hX : κ Polynomial.X = λ₀ (ν Polynomial.X) := by rw [h,map_X]
  rw [p.as_sum_range,map_sum]
  apply Submodule.sum_mem
  intro i hi
  rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,hX,←map_pow,mul_comm,←Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,hp i,rfl⟩)
end Fresh
end Dew71
end
end

/- AtlasDewFiberBound71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace Fresh
variable (h : Fresh E F L H)
variable {A B : Polynomial F} {u : H}
theorem table_finite (E : Type) [Field E] [Algebra E F]
    (A B : Polynomial F) (n : ℕ) : FiniteDimensional E ↥((tableSpace E A B)^n : Submodule E F) := by
  rw [tableSpace,Submodule.span_pow]
  refine FiniteDimensional.span_of_finite E ?_
  induction n with
  | zero => rw [pow_zero];exact Set.finite_singleton _
  | succ n ih => rw [pow_succ];exact ih.mul (finite_entries A B)
include h in
theorem leading (h1 : 1 ∈ tableSpace E A B) (hab : IsCoprime A B) (hb : B ≠ 0)
    (hu : κ B*u = κ A) :
    ∃ l : ℕ, ∀ n ≥ l, ∀ m : ℕ, ∀ v : ℕ → H,
      (∀ i ≤ m,v i ∈ stretch L H ((tableSpace E A B)^(n+1))) →
      (∑ i ∈ range (m+1),v i*u^i) = 0 →
      ∃ z ∈ stretch L H ((tableSpace E A B)^n), v m = κ B * z := by
  obtain ⟨l,hl⟩ := fiber_divide h1
  refine ⟨l,fun n hn m v hv he => ?_⟩
  letI := table_finite E A B (n+1)
  obtain ⟨d,hd,p,hp,hp'⟩ := h.clear (v:=fun i : Fin (m+1) => v i)
    (fun i => hv i (Nat.lt_succ_iff.mp i.isLt))
  let P := ofFn (m+1) p
  have hm : P.natDegree < m+1 := ofFn_natDegree_lt (by omega) _
  have hv' : P.eval₂ κ u = 0 := by
    rw [eval₂_eq_sum_range' _ hm]
    have hs := congrArg (fun x => λ₀ d * x) he
    simp only [mul_sum,mul_zero] at hs
    refine Eq.trans (sum_congr rfl fun i hi => ?_) hs
    rw [show P.coeff i = p ⟨i,mem_range.mp hi⟩ from ofFn_coeff_eq_val_of_lt p _,
      hp',mul_assoc]
  have hc (i j : ℕ) : (P.coeff i).coeff j ∈ (tableSpace E A B)^(n+1) := by
    by_cases hi : i < m+1
    · rw [show P.coeff i = p ⟨i,hi⟩ from ofFn_coeff_eq_val_of_lt p _]
      exact hp _ _
    rw [coeff_eq_zero_of_natDegree_lt (hm.trans_le (not_lt.mp hi)),coeff_zero]
    exact zero_mem _
  obtain ⟨Q,hQ⟩ := line_factor hab hb hu hv'
  rw [hQ] at hc hm
  obtain ⟨R,hR,hr⟩ := line_lead hb (Nat.lt_succ_iff.mp hm) (hl _ hn _ hc)
  rw [←hQ,show P.coeff m = p ⟨m,Nat.lt_succ_self m⟩ from ofFn_coeff_eq_val_of_lt p _] at hr
  have hs : κ (p ⟨m,Nat.lt_succ_self m⟩) = λ₀ d*v m := hp' _
  rw [hr,map_mul] at hs
  refine ⟨d⁻¹ • κ R,Submodule.smul_mem _ _ (h.polynomial_mem hR),?_⟩
  rw [Algebra.smul_def,map_inv₀,mul_left_comm,hs,
    inv_mul_cancel_left₀ ((map_ne_zero_iff λ₀ λ₀.injective).mpr hd)]
end Fresh
end Dew71
end
end

/- AtlasDewRun71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 1500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V W : Submodule E F} {n m i j : ℕ} {x y : F}
variable {u : F}
def boost (x : F) (V : Submodule E F) : Submodule E F :=
  V.map (LinearMap.mul E F x)
theorem boost_iff : y ∈ boost x V ↔ ∃ z ∈ V, x*z = y := Iff.rfl
theorem boost_mem (x : F) (hy : y ∈ V) : x*y ∈ boost x V := boost_iff.mpr ⟨y,hy,rfl⟩
instance boost_finite [FiniteDimensional E V] : FiniteDimensional E (boost x V) := by
  unfold boost
  infer_instance
theorem boost_rank (hx : x ≠ 0) (V : Submodule E F) :
    finrank E (boost x V) = finrank E V := by
  exact (Submodule.equivMapOfInjective (LinearMap.mul E F x) (fun _ _ h => mul_left_cancel₀ hx h) V).finrank_eq.symm
theorem boost_le [FiniteDimensional E V] (x : F) :
    finrank E (boost x V) ≤ finrank E V := by
  by_cases hx : x = 0
  · have hb : boost x V = ⊥ := by simp [boost,hx]
    rw [hb,finrank_bot]
    exact Nat.zero_le _
  exact le_of_eq (boost_rank hx V)
def runSpace (u : F) (V : Submodule E F) : ℕ → Submodule E F
  | 0 => ⊥
  | n+1 => runSpace u V n ⊔ boost (u^n) V
instance runSpace_finite [FiniteDimensional E V] : FiniteDimensional E (runSpace u V n) := by
  induction n with
  | zero => rw [runSpace];infer_instance
  | succ n ih => rw [runSpace];infer_instance
theorem runSpace_mono (u : F) (V : Submodule E F) : Monotone (runSpace u V) :=
  monotone_nat_of_le_succ fun i => by rw [runSpace];exact le_sup_left
theorem runSpace_term (hy : y ∈ V) (hi : i < n) : u^i*y ∈ runSpace u V n :=
  runSpace_mono u V hi (show u^i*y ∈ runSpace u V (i+1) by
    rw [runSpace];exact Submodule.mem_sup_right (boost_mem _ hy))
theorem runSpace_base (u : F) (hy : y ∈ V) (hn : 0 < n) : y ∈ runSpace u V n := by
  simpa using runSpace_term (u:=u) hy hn
theorem runSpace_sum (hx : x ∈ runSpace u V n) :
    ∃ v : ℕ → F, (∀ i,v i ∈ V) ∧ ∑ i ∈ range n,v i*u^i = x := by
  induction n generalizing x with
  | zero =>
    rw [runSpace,Submodule.mem_bot] at hx
    exact ⟨fun _ => 0,fun _ => zero_mem _,by simp [hx]⟩
  | succ n ih =>
    rw [runSpace] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c,hc,rfl⟩ := boost_iff.mp hb
    obtain ⟨v,hv,he⟩ := ih ha
    refine ⟨fun i => if i=n then c else v i, fun i => by dsimp only;split_ifs;exact hc;exact hv _,?_⟩
    dsimp only
    rw [sum_range_succ,ite_eq_left rfl,mul_comm c,←he]
    congr 1
    exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_range.mp hi).ne]
end Dew71
end
end

/- AtlasDewRamp71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V W : Submodule E F} {n m i j : ℕ} {x y : F}
variable {u : F}
variable {b : F}
def Leading (u b : F) (V W : Submodule E F) :=
  ∀ m : ℕ, ∀ v : ℕ → F, (∀ i ≤ m,v i ∈ V) →
    (∑ i ∈ range (m+1),v i*u^i) = 0 → ∃ z ∈ W,v m = b * z
theorem Leading.inter (h : Leading u b V W) (n : ℕ) :
    runSpace u V n ⊓ boost (u^n) V ≤ boost (u^n*b) W := by
  intro x hx
  obtain ⟨v,hv,he⟩ := runSpace_sum hx.1
  obtain ⟨y,hy,rfl⟩ := boost_iff.mp hx.2
  have hzero : (∑ i ∈ range (n+1),(if i=n then y else -v i)*u^i) = 0 := by
    rw [sum_range_succ,ite_eq_left rfl,mul_comm y]
    have hh : (∑ i ∈ range n,(if i=n then y else -v i)*u^i) =
        -∑ i ∈ range n,v i*u^i := by
      rw [←sum_neg_distrib]
      exact sum_congr rfl fun i hi => by rw [ite_eq_right (mem_range.mp hi).ne,neg_mul]
    rw [hh,he,neg_add_cancel]
  obtain ⟨z,hz,hz'⟩ := h n (fun i => if i=n then y else -v i) (fun i _ => by split_ifs;exact hy;exact neg_mem (hv _)) hzero
  rw [ite_eq_left rfl] at hz'
  exact boost_iff.mpr ⟨z,hz,by rw [hz',mul_assoc]⟩
theorem Leading.rank [FiniteDimensional E V] [FiniteDimensional E W]
    (h : Leading u b V W) (hu : u ≠ 0) (n : ℕ) :
    n*finrank E V ≤ finrank E (runSpace u V n) + n*finrank E W := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hr := Submodule.finrank_sup_add_finrank_inf_eq (runSpace u V n) (boost (u^n) V)
    have hi := (Submodule.finrank_mono (h.inter n)).trans (boost_le _)
    rw [boost_rank (pow_ne_zero _ hu)] at hr
    rw [runSpace,Nat.succ_mul,Nat.succ_mul]
    omega
end Dew71
end
end

/- AtlasDewRunUpper71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V W : Submodule E F} {n m i j : ℕ} {x y : F}
variable {u : F}
theorem runSpace_le (h : ∀ i < n, ∀ x ∈ V,u^i*x ∈ W) :
    runSpace u V n ≤ W := by
  induction n with
  | zero => rw [runSpace];exact bot_le
  | succ n ih =>
    rw [runSpace]
    refine sup_le (ih (fun i hi => h i (by omega))) ?_
    intro a ha
    obtain ⟨x,hx,rfl⟩ := boost_iff.mp ha
    exact h n (by omega) x hx
theorem runSpace_add (u : F) (V : Submodule E F) (m n : ℕ) :
    runSpace u V (m+n) ≤ runSpace u V m ⊔ boost (u^m) (runSpace u V n) := by
  apply runSpace_le
  intro i hi z hz
  by_cases h : i < m
  · exact Submodule.mem_sup_left (runSpace_term hz h)
  rw [←Nat.add_sub_of_le (not_lt.mp h), pow_add, mul_assoc]
  exact Submodule.mem_sup_right (boost_mem _ (runSpace_term hz (by omega)))
theorem runSpace_bound (u : F) (V : Submodule E F)
    [FiniteDimensional E V] (m n : ℕ) :
    finrank E (runSpace u V (m+n)) ≤ finrank E (runSpace u V m) + finrank E (runSpace u V n) := by
  have h := Submodule.finrank_mono (runSpace_add u V m n)
  have hh := Submodule.finrank_sup_add_finrank_inf_eq (runSpace u V m)
    (boost (u^m) (runSpace u V n))
  have hi := boost_le (V:=runSpace u V n) (u^m)
  omega
theorem runSpace_mult (u : F) (V : Submodule E F) [FiniteDimensional E V] (m n : ℕ) :
    finrank E (runSpace u V (m*n)) ≤ m*finrank E (runSpace u V n) := by
  induction m with
  | zero => rw [zero_mul,runSpace,finrank_bot,zero_mul]
  | succ m ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact (runSpace_bound u V _ _).trans (Nat.add_le_add_right ih _)
theorem runSpace_next (hx : x ∈ runSpace u V n) : u*x ∈ runSpace u V (n+1) := by
  obtain ⟨v,hv,rfl⟩ := runSpace_sum hx
  rw [mul_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [mul_comm (v i),←mul_assoc,←pow_succ']
  exact runSpace_term (hv _) (Nat.succ_lt_succ (mem_range.mp hi))
def Aff (E : Type) [Field E] [Algebra E F] (u a : F) :=
  ∃ c d : E, a = algebraMap E F c + algebraMap E F d * u
theorem Aff.step {a : F} (h : Aff E u a) (hx : x ∈ runSpace u V n) :
    a*x ∈ runSpace u V (n+1) := by
  obtain ⟨c,d,rfl⟩ := h
  rw [add_mul,mul_assoc,←Algebra.smul_def,←Algebra.smul_def]
  exact add_mem (Submodule.smul_mem _ _ (runSpace_mono u V (Nat.le_succ _) hx))
    (Submodule.smul_mem _ _ (runSpace_next hx))
theorem Aff.pow_step {a : F} (h : Aff E u a) (hx : x ∈ runSpace u V n) (m : ℕ) :
    a^m*x ∈ runSpace u V (n+m) := by
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ',mul_assoc]
    exact h.step ih
end Dew71
end
end

/- AtlasDewRunCompare71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V W : Submodule E F} {n m i j : ℕ} {x y : F}
variable {u : F}
variable {a b z : F} {D : Submodule E F}
theorem runSpace_boost (h : Aff E y a) (h' : Aff E y b) (hu : b*u = a)
    (hv : ∀ w ∈ V,z*w ∈ runSpace y W m) (n : ℕ) :
    boost (b^n*z) (runSpace u V n) ≤ runSpace y W (m+n) := by
  let P := (runSpace y W (m+n)).comap (LinearMap.mul E F (b^n*z))
  suffices hle : runSpace u V n ≤ P from Submodule.map_le_iff_le_comap.mpr hle
  apply runSpace_le
  intro i hi w hw
  change b^n*z*(u^i*w) ∈ runSpace y W (m+n)
  have h1 := h'.pow_step (h.pow_step (hv w hw) i) (n-i)
  rw [show m+i+(n-i) = m+n by omega,←hu,mul_pow] at h1
  rw [show b^n*z*(u^i*w) = b^(n-i)*(b^i*u^i*(z*w)) by
    rw [←mul_assoc _ _ (z*w),←mul_assoc _ _ (u^i),←pow_add,Nat.sub_add_cancel hi.le]
    ring]
  exact h1
theorem natural_scale {d a b c : ℕ} (h : (c+1)*a ≤ c + (c+1)*b+(c+1)*d) :
    a ≤ b+d := by
  by_contra! ha
  have hi := Nat.mul_le_mul_left (c+1) ha
  rw [Nat.mul_succ,mul_add] at hi
  omega
theorem Leading.compare [FiniteDimensional E V] [FiniteDimensional E W]
    [FiniteDimensional E D] {g : F} (hp : Leading u g V D) (hu : u ≠ 0)
    (h : Aff E y a) (h' : Aff E y b) (hbu : b*u = a) (hb : b ≠ 0)
    (hz : z ≠ 0) (hv : ∀ w ∈ V,z*w ∈ runSpace y W m) (q : ℕ) :
    q*finrank E V ≤ finrank E (runSpace y W q) + q*finrank E D := by
  let c := finrank E (runSpace y W m)
  let n := (c+1)*q
  have hl := hp.rank hu n
  have hi := Submodule.finrank_mono (runSpace_boost h h' hbu hv n)
  rw [boost_rank (mul_ne_zero (pow_ne_zero _ hb) hz)] at hi
  have hh := (runSpace_bound y W m n).trans (Nat.add_le_add_left (runSpace_mult y W (c+1) q) c)
  apply natural_scale (c:=c)
  rw [←mul_assoc,←mul_assoc (c+1) q]
  exact hl.trans (Nat.add_le_add_right (hi.trans hh) _)
end Dew71
end
end

/- AtlasDewFree71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace Fresh
variable (h : Fresh E F L H)
variable {A B : Polynomial F} {u a b y : H}
include h in
theorem compare (h1 : 1 ∈ tableSpace E A B) (hab : IsCoprime A B)
    (ha : A ≠ 0) (hb : B ≠ 0) (hu : κ B*u = κ A)
    (h₁ : Aff L y a) (h₂ : Aff L y b) (he : b*u = a) (hb' : b ≠ 0) :
    ∃ l : ℕ, ∀ n ≥ l, ∀ W : Submodule L H, [FiniteDimensional L W] →
      ∀ (m q : ℕ) (z : H), z ≠ 0 →
      (∀ w ∈ (Submodule.span L (lifted H '' entries A B))^(n+1), z*w ∈ runSpace y W m) →
      q*finrank E ↥((tableSpace E A B)^(n+1) : Submodule E F) ≤ finrank L (runSpace y W q) +
      q*finrank E ↥((tableSpace E A B)^n : Submodule E F) := by
  obtain ⟨l,hl⟩ := h.leading h1 hab hb hu
  refine ⟨l,?_⟩
  intro n hn W _ m q z hz hv
  have hu' : u ≠ 0 := by
    intro h'
    rw [h',mul_zero] at hu
    exact (map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr ha hu.symm
  letI := table_finite E A B n
  letI := table_finite E A B (n+1)
  letI := h.finite (V:=((tableSpace E A B)^n : Submodule E F))
  letI := h.finite (V:=((tableSpace E A B)^(n+1) : Submodule E F))
  have hp : Leading u (κ B) (stretch L H ((tableSpace E A B)^(n+1)))
      (stretch L H ((tableSpace E A B)^n)) := hl n hn
  rw [←h.power] at hv
  have hh := hp.compare hu' h₁ h₂ he hb' hz hv q
  rw [h.rank,h.rank] at hh
  exact hh
end Fresh
end Dew71
end
end

/- AtlasDewImageSpace71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical Pointwise
variable {E F σ : Type} [Field E] [Field F] [Algebra E F]
  {φ : MvPolynomial σ E →ₐ[E] F}
  {w : σ → ℕ} {m n q k : ℕ} {x y : F} {i : σ}
theorem total_of_cap {b : ℕ} {σ : Type} {H : MvPolynomial σ E}
    (h : WeightCap (fun _ => 1) b H) : H.totalDegree ≤ b := by
  apply Finset.sup_le
  intro a ha
  change Finsupp.degree a ≤ _
  rw [Finsupp.degree_eq_weight_one]
  exact h a ha
def imageSpace (φ : MvPolynomial σ E →ₐ[E] F) (w : σ → ℕ) (m : ℕ) : Submodule E F where
  carrier := {x | Fits φ.toRingHom w m x}
  zero_mem' := Fits.zero
  add_mem' := by
    rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    exact ⟨_,hp.add hq,map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨p,hp,rfl⟩
    exact ⟨MvPolynomial.C c * p,hp.scal c,by
      rw [map_mul,Algebra.smul_def];exact congrArg (· * φ p) (φ.commutes c)⟩
theorem imageSpace_iff : x ∈ imageSpace φ w n ↔ Fits φ.toRingHom w n x := Iff.rfl
theorem imageSpace_mul (hx : x ∈ imageSpace φ w m) (hy : y ∈ imageSpace φ w n) :
    x*y ∈ imageSpace φ w (m+n) := by
  obtain ⟨p,hp,rfl⟩ := hx
  obtain ⟨q,hq,rfl⟩ := hy
  exact ⟨_,hp.mul hq,map_mul _ _ _⟩
theorem imageSpace_mono (φ : MvPolynomial σ E →ₐ[E] F) (w : σ → ℕ) :
    Monotone (imageSpace φ w) := by
  rintro m n h _ ⟨p,hp,rfl⟩
  exact ⟨p,hp.mono h,rfl⟩
def ordinaryMap (φ : MvPolynomial σ E →ₐ[E] F) (m : ℕ) :
    quotientDegreeLE (RingHom.ker φ.toRingHom) m →ₗ[E] F :=
  (Ideal.Quotient.liftₐ (RingHom.ker φ.toRingHom) φ (fun _ h => h)).toLinearMap.domRestrict _
theorem ordinary_range (φ : MvPolynomial σ E →ₐ[E] F) (m : ℕ) :
    imageSpace φ (fun _ => 1) m = LinearMap.range (ordinaryMap φ m) := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨⟨Ideal.Quotient.mk _ p,mk_mem_quotientDegreeLE (total_of_cap hp)⟩,rfl⟩
  · rintro ⟨⟨v,hv⟩,rfl⟩
    obtain ⟨p,hp,rfl⟩ := mem_quotientDegreeLE.mp hv
    exact ⟨p,WeightCap.of_total hp,rfl⟩
instance ordinary_finite [Finite σ] :
    FiniteDimensional E (imageSpace φ (fun _ => 1) m) := by
  rw [ordinary_range]
  infer_instance
theorem ordinary_rank [Finite σ] (φ : MvPolynomial σ E →ₐ[E] F) (m : ℕ) :
    finrank E (imageSpace φ (fun _ => 1) m) ≤
      affineHilbertFunction (RingHom.ker φ.toRingHom) m := by
  rw [ordinary_range]
  exact LinearMap.finrank_range_le _
end Dew71
end
end

/- AtlasDewMultiply71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical Pointwise
variable {E F σ : Type} [Field E] [Field F] [Algebra E F]
  {φ : MvPolynomial σ E →ₐ[E] F}
  {w : σ → ℕ} {m n q k : ℕ} {x y : F} {i : σ}
theorem product_tuple {s : Set F} (hx : x ∈ s^k) :
    ∃ y : Fin k → F, (∀ i,y i ∈ s) ∧ ∏ i,y i = x := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero] at hx
    exact ⟨fun _ => 1,fun i => Fin.elim0 i,by simpa using (show x=1 from hx).symm⟩
  | succ k ih =>
    rw [pow_succ'] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := ih hb
    refine ⟨Fin.cons a v,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using ha
      | succ i => simpa using hv i
    · rw [Fin.prod_univ_succ]
      simp
theorem block_span {s : Set F} {z : F}
    (h : ∀ y : Fin k → F, (∀ i,y i ∈ s) → z * ∏ i,y i ∈ imageSpace φ w q) :
    ∀ x ∈ (Submodule.span E s)^k,z*x ∈ imageSpace φ w q := by
  rw [Submodule.span_pow]
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,hv,rfl⟩ := product_tuple hx
    exact h _ hv
  | zero => rw [mul_zero];exact zero_mem _
  | add _ _ _ _ ha hb => rw [mul_add];exact add_mem ha hb
  | smul c _ _ ha =>
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ ha
theorem block_iterate {V : Submodule E F} {z : F}
    (h : ∀ x ∈ V, z*x ∈ imageSpace φ w q) (n : ℕ) :
    ∀ x ∈ V^n,z^n*x ∈ imageSpace φ w (n*q) := by
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero,one_mul,zero_mul]
    rw [pow_zero] at hx
    obtain ⟨c,rfl⟩ := Submodule.mem_one.mp hx
    exact ⟨_,WeightCap.const c,φ.commutes c⟩
  | succ n ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on
      (C:=fun x => z^(n+1)*x ∈ imageSpace φ w ((n+1)*q)) hx ?_ ?_
    · intro a ha b hb
      rw [Nat.succ_mul,pow_succ,mul_mul_mul_comm]
      exact imageSpace_mul (ih _ ha) (h _ hb)
    · intro a b ha hb;rw [mul_add];exact add_mem ha hb
theorem block_pad {V : Submodule E F} {z : F} (h1 : 1 ∈ V) (hk : 0 < k)
    (h : ∀ x ∈ V^k, z*x ∈ imageSpace φ w (k*q)) (hz : z ≠ 0) (n : ℕ) :
    ∃ v : F,v ≠ 0 ∧ ∀ x ∈ V^n,v*x ∈ imageSpace φ w ((n+k)*q) := by
  let j := n/k+1
  have hlo : n ≤ k*j := by
    have h' := Nat.mod_add_div n k
    have hm := Nat.mod_lt n hk
    rw [show j=n/k+1 from rfl,Nat.mul_succ]
    omega
  have hhi : j*k ≤ n+k := by
    unfold j
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  refine ⟨z^j,pow_ne_zero _ hz,fun x hx => ?_⟩
  have hb := block_iterate h j
  rw [←pow_mul,←mul_assoc] at hb
  exact imageSpace_mono _ _ (Nat.mul_le_mul_right _ hhi) (hb _ (power_mono h1 hlo hx))
end Dew71
end
end

/- AtlasDewJetRun71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset Module Koala73.Geometry MvPolynomial
open scoped Classical Pointwise
variable {E F σ : Type} [Field E] [Field F] [Algebra E F]
  {φ : MvPolynomial σ E →ₐ[E] F}
  {w : σ → ℕ} {m n q k : ℕ} {x y : F} {i : σ}
theorem reduced_degree [Fintype σ] (hw : ∀ j,j ≠ i → 1 ≤ w j) (a : σ →₀ ℕ) :
    (a.erase i).degree ≤ Finsupp.weight w a := by
  rw [Finsupp.degree_eq_weight_one,Finsupp.weight_eq_sum,Finsupp.weight_eq_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases h : j=i
  · simp [h]
  rw [Finsupp.erase_ne h]
  exact Nat.mul_le_mul_left _ (hw _ h)
theorem run_monomial [Fintype σ] (hw : ∀ j,j ≠ i → 1 ≤ w j)
    (a : σ →₀ ℕ) (c : E) (ha : Finsupp.weight w a ≤ q) (hi : a i < m) :
    φ (monomial a c) ∈ runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _ => 1) q) m := by
  have h : φ (monomial (a.erase i) c) ∈ imageSpace φ (fun _ => 1) q := by
    exact ⟨_,WeightCap.of_total ((totalDegree_monomial_le _ _).trans
      ((reduced_degree hw a).trans ha)),rfl⟩
  have hs := runSpace_term (u:=φ (MvPolynomial.X i)) h hi
  rwa [←map_pow,←map_mul,X_pow_eq_monomial,monomial_mul_monomial,one_mul,
    Finsupp.single_add_erase] at hs
theorem run_weighted [Fintype σ] (hw : ∀ j,j ≠ i → 1 ≤ w j)
    (hx : x ∈ imageSpace φ w q) :
    ∃ m, x ∈ runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _ => 1) q) m := by
  obtain ⟨p,hp,rfl⟩ := hx
  refine ⟨(p.support.sup (fun a => a i))+1,?_⟩
  change φ p ∈ _
  conv_rhs => rw [as_sum p,map_sum]
  refine Submodule.sum_mem _ fun a ha => run_monomial hw a _ (hp a ha) ?_
  exact Nat.lt_succ_of_le (le_sup (f:=fun a => a i) ha)
theorem runSpace_common {V W : Submodule E F} [FiniteDimensional E V] {u : F}
    (h : ∀ y ∈ V, ∃ m,y ∈ runSpace u W m) :
    ∃ m, V ≤ runSpace u W m := by
  obtain ⟨v,hv,he⟩ := Fresh.basis (V:=V)
  choose m hm using fun j => h (v j) (by rw [←he];exact Submodule.subset_span ⟨j,rfl⟩)
  refine ⟨univ.sup m,?_⟩
  conv_lhs => rw [←he]
  rw [Submodule.span_le]
  rintro _ ⟨j,rfl⟩
  exact runSpace_mono _ _ (le_sup (f:=m) (mem_univ j)) (hm j)
theorem run_weighted_uniform [Fintype σ] (hw : ∀ j,j ≠ i → 1 ≤ w j)
    {V : Submodule E F} [FiniteDimensional E V]
    (h : ∀ y ∈ V,x*y ∈ imageSpace φ w q) :
    ∃ m, ∀ y ∈ V,x*y ∈ runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _ => 1) q) m := by
  have hc (z : F) (hz : z ∈ boost x V) :
      ∃ m, z ∈ runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _ => 1) q) m := by
    obtain ⟨y,hy,rfl⟩ := boost_iff.mp hz
    exact run_weighted hw (h _ hy)
  obtain ⟨m,hm⟩ := runSpace_common hc
  exact ⟨m,fun _ hy => hm (boost_mem _ hy)⟩
theorem ordinary_run [Finite σ] (φ : MvPolynomial σ E →ₐ[E] F) (i : σ) (q m : ℕ) :
    finrank E (runSpace (φ (MvPolynomial.X i)) (imageSpace φ (fun _ => 1) q) m) ≤
      affineHilbertFunction (RingHom.ker φ.toRingHom) (m+q) := by
  refine (Submodule.finrank_mono ?_).trans (ordinary_rank φ _)
  refine runSpace_le fun j hj x hx => ?_
  have hx' : φ (MvPolynomial.X i)^j ∈ imageSpace φ (fun _ => 1) j := by
    rw [←map_pow]
    exact ⟨_,((WeightCap.var _).pow j).mono (by simp),rfl⟩
  exact imageSpace_mono _ _ (Nat.add_le_add_right hj.le _) (imageSpace_mul hx' hx)
end Dew71
end
end

/- AtlasDewFreeRank71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Module
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F] [Algebra E F] {s : Set F}
  {V : Submodule E F} {n m i j : ℕ} {x y : F}
variable {L H : Type} [Field L] [Field H] [Algebra (Polynomial E) L]
  [IsFractionRing (Polynomial E) L] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] [Algebra L H] {I J : Type}
local notation "ν" => algebraMap (Polynomial E) L
local notation "κ" => algebraMap (Polynomial F) H
local notation "λ₀" => algebraMap L H
namespace Fresh
variable (h : Fresh E F L H)
variable {A B : Polynomial F} {u a b : H}
  {σ : Type} [Fintype σ] {i : σ} {w : σ → ℕ}
  {φ : MvPolynomial σ L →ₐ[L] H} {k D : ℕ}
include h in
theorem upper (h1 : 1 ∈ tableSpace E A B) (hab : IsCoprime A B)
    (ha : A ≠ 0) (hb : B ≠ 0) (hu : κ B*u = κ A)
    (h₁ : Aff L (φ (MvPolynomial.X i)) a) (h₂ : Aff L (φ (MvPolynomial.X i)) b)
    (he : b*u = a) (hb' : b ≠ 0)
    (hw : ∀ j,j ≠ i → 1 ≤ w j) (hk : 0 < k)
    (hblock : ∃ z : H, z ≠ 0 ∧ ∀ (y : Fin k → Bool) (l : Fin k → ℕ),
      Fits φ.toRingHom w (k*D)
        (z * ∏ i,(if y i then A.map (lifted H) else B.map (lifted H)).coeff (l i))) :
    ∃ l : ℕ, ∀ n ≥ l,
      let q := (n+1+k)*D
      q*finrank E ↥((tableSpace E A B)^(n+1) : Submodule E F) ≤
      MvPolynomial.affineHilbertFunction (RingHom.ker φ.toRingHom) (q+q) +
      q*finrank E ↥((tableSpace E A B)^n : Submodule E F) := by
  obtain ⟨l,hl⟩ := h.compare h1 hab ha hb hu h₁ h₂ he hb'
  let V := Submodule.span L (lifted H '' entries A B)
  have heV : V = stretch L H (tableSpace E A B) := (h.span _).symm
  have h1' : 1 ∈ V := by
    rw [heV]
    exact Submodule.subset_span ⟨1,h1,map_one _⟩
  obtain ⟨z,hz,hz'⟩ := hblock
  have hh : ∀ x ∈ V^k,z*x ∈ imageSpace φ w (k*D) := by
    apply block_span
    intro y hy
    have hi (i : Fin k) : ∃ t : Bool, ∃ j : ℕ,
        y i = (if t then A.map (lifted H) else B.map (lifted H)).coeff j := by
      obtain ⟨x,hx,he⟩ := hy i
      rcases hx with ⟨j,rfl⟩|⟨j,rfl⟩
      · exact ⟨true,j,he.symm.trans (coeff_map _ _).symm⟩
      · exact ⟨false,j,he.symm.trans (coeff_map _ _).symm⟩
    choose t j hej using hi
    simp_rw [hej]
    exact hz' t j
  refine ⟨l,fun n hn => ?_⟩
  let q := (n+1+k)*D
  have hfin := table_finite E A B (n+1)
  have hfin' : FiniteDimensional L ↥(V^(n+1) : Submodule L H) := by
    unfold V
    rw [←h.power]
    exact h.finite (V:=((tableSpace E A B)^(n+1):Submodule E F))
  obtain ⟨r,hr,hr'⟩ := block_pad h1' hk hh hz (n+1)
  obtain ⟨m,hm⟩ := run_weighted_uniform hw hr'
  exact (hl n hn _ m q r hr hm).trans (Nat.add_le_add_right (ordinary_run _ _ _ _) _)
end Fresh
end Dew71
end
end

/- AtlasDewIncrement71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Filter Koala73.Geometry
open scoped Classical
variable {d t : ℕ} {V F : ℕ → ℕ} {q c : ℚ}
variable {k D : ℕ} {b e : ℚ}
theorem cap_shift_monomial (d k : ℕ) (b : ℚ) :
    ∃ P : ℚ[X], P.natDegree ≤ d ∧ P.coeff d ≤ b ∧
      ∀ n : ℕ,P.eval (n:ℚ) = b*((n:ℚ)+(k:ℚ))^d := by
  let P := taylor (k:ℚ) (monomial d b)
  refine ⟨P,?_,?_,fun n => ?_⟩
  · unfold P
    rw [natDegree_taylor,natDegree_monomial]
    split <;> omega
  · by_cases hb : b=0
    · simp [P,hb]
    have he := coeff_taylor_natDegree (k:ℚ) (monomial d b)
    rw [natDegree_monomial_eq _ hb,leadingCoeff_monomial] at he
    exact he.le
  · unfold P
    rw [taylor_eval,eval_monomial]
theorem cap_from_increment (hD : 0 < D)
    (h : ∃ l : ℕ,∀ n ≥ l, let m := (n+1+k)*D
        m*V (n+1) ≤ F (m+m)+m*V n)
    (hf : Cap F (d+1) c) (he : c < e)
    (hb : e*2^(d+1)*(D:ℚ)^d ≤ ((d+1:ℕ):ℚ)*b) :
    Cap V (d+1) b := by
  let U := fun n => V n - V (n-1)
  refine Dew71.accumulate (F:=U) (t:=1) (c:=e*2^(d+1)*(D:ℚ)^d)
    (fun n => by unfold U;rw [Nat.add_sub_cancel];omega) ?_ (by decide) (by omega) (by simpa using hb)
  obtain ⟨P,hP,hP',hp⟩ := cap_shift_monomial d k (e*2^(d+1)*(D:ℚ)^d)
  refine ⟨P,hP,hP',?_⟩
  obtain ⟨l,hl⟩ := h
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hf.strict he)
  filter_upwards [eventually_ge_atTop (l+1+a)] with n hn
  let m := (n+k)*D
  have hm : n ≤ m := (show n ≤ n+k by omega).trans (Nat.le_mul_of_pos_right _ hD)
  have hm' : 0 < m := by omega
  have hc : m*U n ≤ F (m+m) := by
    have hh := hl (n-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hh
    change m*V n ≤ F (m+m)+m*V (n-1) at hh
    rw [show U n = V n - V (n-1) from rfl,Nat.mul_sub]
    omega
  rw [hp]
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < m from by positivity)
  apply le_trans (show (m:ℚ)*U n ≤ F (m+m) from by exact_mod_cast hc)
  refine (ha _ (by omega : a ≤ m+m)).le.trans (le_of_eq ?_)
  unfold m
  push_cast
  rw [show (n+k : ℚ)*D+(n+k)*D = 2*((n+k)*D) by ring,pow_succ,mul_pow,mul_pow,pow_succ]
  ring
end Dew71
end
end

/- AtlasDewRatio71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable [Algebra E H] [Algebra k F]
  {θ : MvPolynomial Coord E →ₐ[E] H} {κ₀ : K →+* k}
local notation "β₀" => algebraMap E H
theorem Fresh.lift_entry (h : Fresh k F E H) (ρ : E →+* F)
    (hi : (algebraMap E H).comp ι = (lifted H).comp (ρ.comp ι))
    (R : Polynomial K) :
    κ (R.map (ρ.comp ι)) = β₀ (eval 0 (translate ι (ν Polynomial.X) R)) := by
  have he := shifted_value β₀ ι (ν Polynomial.X) R
  rw [h,map_X,hi,←Polynomial.map_map,fresh_eval] at he
  rw [←he]
  simpa only [map_zero] using eval_map_apply (p:=translate ι (ν Polynomial.X) R) β₀ 0
theorem aff_ratio (p q r t : E) (a b z : H)
    (hm : ∀ c, z ≠ β₀ c) (hp : p*q-r*t ≠ 0) (hb : b ≠ 0)
    (he : β₀ p*a + β₀ t*b = z*(β₀ r*a + β₀ q*b)) :
    ∃ x y : H,Aff E z x ∧ Aff E z y ∧ y*(a/b)=x ∧ y ≠ 0 := by
  refine ⟨z*β₀ q-β₀ t,β₀ p-z*β₀ r,⟨-t,q,?_⟩,⟨p,-r,?_⟩,?_,?_⟩
  · rw [map_neg];ring
  · rw [map_neg];ring
  · rw [←mul_div_assoc,div_eq_iff hb]
    linear_combination he
  · intro hy
    by_cases hr : r=0
    · rw [hr,map_zero,mul_zero,sub_zero] at hy
      have h := (map_eq_zero_iff β₀ (algebraMap E H).injective).mp hy
      exact hp (by rw [h,hr,zero_mul,zero_mul,sub_zero])
    apply hm (p/r)
    rw [map_div₀,eq_div_iff ((map_ne_zero_iff β₀ (algebraMap E H).injective).mpr hr)]
    exact (sub_eq_zero.mp hy).symm
theorem Reconstruction.ratio (g : Reconstruction φ b ι (ν Polynomial.X) M d n s)
    (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀)
    (hQ : κ g.den ≠ 0)
    (hθ : θ (MvPolynomial.X M.value) = κ g.num / κ g.den)
    (hg : Continued θ.toRingHom b ι (ν Polynomial.X) M d
      (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n) :
    ∃ x y : H,Aff E (θ (MvPolynomial.X M.value)) x ∧ Aff E (θ (MvPolynomial.X M.value)) y ∧
      y*(κ g.A/κ g.B) = x ∧ y ≠ 0 := by
  have hh : κ g.num = θ (MvPolynomial.X M.value)*κ g.den := by
    rw [hθ,div_mul_cancel₀ _ hQ]
  have hm := hg.moving
  rw [base_is] at hm
  unfold num den Duo.mixP Duo.mixQ at hh
  simp only [map_add,map_mul,h.lift_entry _ (h.const_map hc hi)] at hh
  exact aff_ratio _ _ _ _ _ _ _ hm
    ((b.shift ι (ν Polynomial.X)).unit_at_zero hg.fresh)
    ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB) hh
end Dew71
end
end

/- AtlasDewCoeffRank71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable [Algebra E H] [Algebra k F]
  {θ : MvPolynomial Coord E →ₐ[E] H} {κ₀ : K →+* k}
def coeffRank (k : Type) [Field k] [Algebra k F] (A B : Polynomial F) (n : ℕ) :=
  Module.finrank k ↥((tableSpace k A B)^n : Submodule k F)
variable {e a : ℚ}
theorem Reconstruction.rank [Infinite E] (g : Reconstruction φ b ι (ν Polynomial.X) M d n r.x)
    (h : Fresh k F E H)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀)
    (hQ : κ g.den ≠ 0)
    (hθ : θ (MvPolynomial.X M.value) = κ g.num / κ g.den)
    (hg : Continued θ.toRingHom b ι (ν Polynomial.X) M d
      (g.A.map (lifted H)) (g.B.map (lifted H)) g.size n)
    (hr : r.Valid b.d) (hk : l = 1000000) (hn : 2*r.x+l ≤ n)
    (hW : M.Small W s) (hw : ∀ j,j ≠ M.value → 1 ≤ W j) (hs : 0 < s)
    (hp : RingHom.ker θ.toRingHom = RingHom.ker φ)
    (hm : dim (RingHom.ker φ) = m+1)
    (he : (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff < e)
    (ha : e*2^(m+1)*((65000*s:ℕ):ℚ)^m ≤ ((m+1:ℕ):ℚ)*a) :
    Cap (coeffRank k g.A g.B) (m+1) a := by
  obtain ⟨x,y,hx,hy,hxy,hy'⟩ := g.ratio h hc hi hQ hθ hg
  have hu : κ g.B*(κ g.A / κ g.B) = κ g.A :=
    mul_div_cancel₀ _ ((map_ne_zero_iff κ (IsFractionRing.injective ..)).mpr g.neB)
  have h1 : 1 ∈ tableSpace k g.A g.B :=
    Submodule.subset_span (Or.inl ⟨_,g.normalized⟩)
  have hi' := h.upper (φ:=θ) h1 g.coprime g.neA g.neB hu hx hy hxy hy' hw
    (show 0 < l by omega) (hg.block hr hk g.upper hn hW)
  rw [hp] at hi'
  have hh : Cap (MvPolynomial.affineHilbertFunction (RingHom.ker φ)) (m+1)
      (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff := by
    rw [←hm]
    exact ⟨_,le_rfl,le_rfl,(MvPolynomial.eventually_eval_affineHilbertPolynomial _).mono
      fun _ h => h.ge⟩
  exact cap_from_increment (k:=l) (D:=65000*s) (by positivity) hi' hh he ha
end Dew71
end
end

/- AtlasDewFreshPrime71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
open MvPolynomial
variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
theorem prime_antichain (hg : G.IsPrime) (hp : G ≤ D) (hd : 0 < dim D)
    (h : dim G ≤ dim D) : G = D := by
  refine le_antisymm hp ?_
  intro a ha
  by_contra hn
  have h' : G ⊔ Ideal.span {a} ≤ D :=
    sup_le hp ((Ideal.span_singleton_le_iff_mem _).mpr ha)
  have hd' : dim D ≤ dim G - 1 :=
    (natDegree_affineHilbertPolynomial_le_of_le h').trans (cut_drop hg hn)
  omega
theorem prime_first (hg : G.IsPrime) (hr : R ≠ 0) (hR : R ∈ G) : dim G ≤ 2 := by
  have he : dim (⊥ : Ideal (MvPolynomial Coord E)) = 3 := by
    rw [dim,natDegree_affineHilbertPolynomial_bot];simp
  have hp : (⊥ : Ideal (MvPolynomial Coord E)).IsPrime := Ideal.isPrime_bot
  have hh : (⊥ : Ideal (MvPolynomial Coord E)) ⊔ Ideal.span {R} ≤ G :=
    sup_le bot_le ((Ideal.span_singleton_le_iff_mem _).mpr hR)
  have hd : dim G ≤ dim (⊥ : Ideal (MvPolynomial Coord E))-1 :=
    (natDegree_affineHilbertPolynomial_le_of_le hh).trans (cut_drop hp hr)
  omega
theorem prime_second (hr : Prime R) (hR : R ∈ G)
    (hs : S ∉ Ideal.span {R}) (hS : S ∈ G) : dim G ≤ 1 := by
  have hp := Ideal.isPrime_span_singleton_of_prime hr
  have hh : Ideal.span {R} ⊔ Ideal.span {S} ≤ G :=
    sup_le ((Ideal.span_singleton_le_iff_mem _).mpr hR)
      ((Ideal.span_singleton_le_iff_mem _).mpr hS)
  have hd : dim G ≤ dim (Ideal.span {R})-1 :=
    (natDegree_affineHilbertPolynomial_le_of_le hh).trans (cut_drop hp hs)
  have he := prime_first hp hr.ne_zero (Ideal.mem_span_singleton_self R)
  omega
end Dew71
end
end
end AgMerge_Frost089

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewShort71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}
def ShortEq (k : Type) [Field k] [Algebra (Polynomial k) E]
    (R : MvPolynomial Coord E) : Prop :=
  ∃ (S : MvPolynomial Coord (Polynomial k)) (N g : ℕ),
    Sheet Fin.val N g S ∧ g + N*106531 < 2130706433 ∧
    R = MvPolynomial.map (algebraMap (Polynomial k) E) S
def ChartBound (k : Type) [Field k] [Algebra (Polynomial k) E]
    (D : Ideal (MvPolynomial Coord E)) (R : MvPolynomial Coord E) (m : ℕ) : Prop :=
  ∀ G : Ideal (MvPolynomial Coord E), G.IsPrime → G ≤ D →
    (∀ S ∈ D, ShortEq k S → S ∈ G) → R ∈ G → dim G ≤ m+1
theorem chart_three (h : R ∈ D) (hR : ShortEq k R) (hr : R ≠ 0) :
    ChartBound k D S 1 := fun _ hg _ h' _ => prime_first hg hr (h' _ h hR)
theorem chart_two {T : MvPolynomial Coord E} (h : R ∈ D)
    (hR : ShortEq k R) (hr : Prime R) (hs : S ∉ Ideal.span {R}) (hS : S ∈ D)
    (h' : ShortEq k S ∨ S = T) :
    ChartBound k D T 0 := by
  intro G _ _ hh ht
  refine prime_second hr (hh _ h hR) hs ?_
  rcases h' with h'|rfl
  · exact hh _ hS h'
  · exact ht
variable [Algebra k F] [Algebra E H]
theorem OldPoint.extend (h : OldPoint k φ δ₀ P Q) (hf : Fresh k F E H)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hR : R ∈ RingHom.ker φ) (hr : ShortEq k R) :
    R ∈ RingHom.ker (newPoint E H P Q).toRingHom := by
  obtain ⟨S,N',g',hs,hn,rfl⟩ := hr
  refine h.lift hf S hs hR ?_
  intro i hi
  have hh := (map_ne_zero_iff (baseMap φ) (baseMap φ).injective).mpr
    (hchar i (by omega))
  rwa [map_add,map_natCast,map_one] at hh
end Dew71
end
end

/- AtlasDewScalarRank71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}
variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H
variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}
local notation "Coord" => Fin 3
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}
variable {A B : Polynomial H} {χ : K →+* H} {z w : H}
variable {r : Rate} {W : Coord → ℕ} {l : ℕ}
variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}
variable [Algebra k F] [Infinite E]
theorem Reconstruction.scalar_rank
    (g : Reconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x)
    (hc : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c)
    (hi : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hf : ∀ i,nodeAt ι (ν Polynomial.X) i ≠ 0)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hgap : r.x ≤ 2*f.gap) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hW : (scalarMotion d R).Small W s) (hw : ∀ j,j ≠ 0 → 1 ≤ W j) (hs : 0 < s)
    (hR : R ∈ RingHom.ker φ) (hR' : ShortEq k R)
    (hcut : ChartBound k (RingHom.ker φ)
      ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) m)
    (hm : dim (RingHom.ker φ) = m+1)
    (he : (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff < e)
    (ha : e*2^(m+1)*((65000*s:ℕ):ℚ)^m ≤ ((m+1:ℕ):ℚ)*a) :
    Cap (coeffRank k g.A g.B) (m+1) a := by
  let H := FractionRing (Polynomial F)
  letI := (freshMap k E F H).toAlgebra
  have h : Fresh k F E H := fun p => freshMap_apply p
  obtain ⟨δ,hδ⟩ := natural_exists F H
  let θ := newPoint E H g.num g.den
  have hp : 0 < n := by omega
  have hι (a : K) : d (ι a) = 0 := by rw [hi,RingHom.comp_apply,hd.constant]
  have ho := g.old hd hc hι hf hp hgap
  have hker := ho.specialize h
  have hgen : ∀ S ∈ RingHom.ker φ,ShortEq k S → S ∈ RingHom.ker θ.toRingHom :=
    fun _ => ho.extend h hchar
  have hsep : φ (MvPolynomial.pderiv 2 R) ≠ 0 := by
    have h0 : φ (MvPolynomial.pderiv 2 R * MvPolynomial.pderiv 2 R) ≠ 0 := g.orbit.denom
    rw [map_mul] at h0
    exact left_ne_zero_of_mul h0
  have hor := ho.orbit h hd hδ (hgen _ hR hR') hsep
  have hθ : θ (MvPolynomial.X (scalarMotion d R).value) =
      algebraMap (Polynomial F) H g.num / algebraMap (Polynomial F) H g.den := by
    change newPoint E H _ _ (MvPolynomial.X 0) = _
    rw [newPoint_var]
    change newJet H g.num g.den 0 = _
    rw [newJet,rawJet,pow_one]
  have hQ : algebraMap (Polynomial F) H g.den ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ..)).mpr fun h' =>
      g.unit hf hp (by rw [h',eval_zero])
  have hg := g.continued h hc hi hd hδ hf hp
    (fun i hi' => hchar i (by omega)) hor hker hθ
  refine g.rank h hc hi hQ hθ hg hr rfl hn hW hw hs ?_ hm he ha
  apply prime_antichain (RingHom.ker_isPrime _) hker (by omega)
  rw [hm]
  exact hcut _ (RingHom.ker_isPrime _) hker hgen (hg.singular g.upper (by omega))
end Dew71
end
end

/- AtlasDewLength71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
def slot (I J : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :=
  (J.restrictScalars E).map (Ideal.Quotient.mkₐ E (I ⊔ thick x (n+1))).toLinearMap
def jetLength (I J : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :=
  Module.finrank E (slot I J x n)
theorem slot_mem (g : MvPolynomial σ E) (hg : g ∈ J) :
    Ideal.Quotient.mk (I ⊔ thick x (n+1)) g ∈ slot I J x n :=
  Submodule.mem_map.mpr ⟨g,hg,rfl⟩
theorem split_jet (I J : Ideal (MvPolynomial σ E)) (x : σ → E) (n : ℕ) :
    localSize I x n = localSize (I ⊔ J) x n + jetLength I J x n := by
  let h : I ⊔ thick x (n+1) ≤ I ⊔ J ⊔ thick x (n+1) :=
    sup_le_sup_right le_sup_left _
  let f := (Ideal.Quotient.factorₐ E h).toLinearMap
  have he : LinearMap.ker f = slot I J x n := by
    ext y
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk (I ⊔ J ⊔ thick x (n+1)) p = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem,sup_right_comm I J]
    constructor
    · intro hp
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hp
      rw [map_add,Ideal.Quotient.eq_zero_iff_mem.mpr ha,zero_add]
      exact slot_mem _ hb
    · intro hp
      obtain ⟨a,ha,he⟩ := Submodule.mem_map.mp hp
      change Ideal.Quotient.mk _ a = Ideal.Quotient.mk _ p at he
      have hh := Ideal.Quotient.eq.mp he.symm
      exact Submodule.mem_sup.mpr ⟨_,hh,_,ha,sub_add_cancel _ _⟩
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (Ideal.Quotient.factor_surjective h),finrank_top,he] at hr
  exact hr.symm
theorem jet_le (h : I ≤ A) (hh : A ≤ I ⊔ J) :
    localSize I x n = localSize A x n + jetLength I J x n - jetLength A J x n := by
  have hi : A ⊔ J = I ⊔ J :=
    le_antisymm (sup_le hh le_sup_right) (sup_le_sup_right h _)
  have h1 := split_jet I J x n
  have h2 := split_jet A J x n
  rw [hi] at h2
  omega
end Dew71
end
end

/- AtlasDewSlot71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
theorem jet_mul (I J : Ideal (MvPolynomial σ E)) (hg : g ∈ thick x q) (n : ℕ) :
    jetLength I (Ideal.span {g} * J) x (n+q) ≤ jetLength I J x n := by
  let L := I ⊔ thick x (n+q+1)
  let B := I ⊔ thick x (n+1)
  let f : (MvPolynomial σ E ⧸ B) →ₗ[MvPolynomial σ E] (MvPolynomial σ E ⧸ L) :=
    Submodule.liftQ B
      ((Ideal.Quotient.mkₐ (MvPolynomial σ E) L).toLinearMap.comp
        (LinearMap.mulLeft (MvPolynomial σ E) g))
      (by
        intro p hp
        rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mulLeft_apply,
          AlgHom.toLinearMap_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
        obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hp
        rw [mul_add]
        refine Ideal.add_mem L (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ ha))
          (Ideal.mem_sup_right ?_)
        rw [show n+q+1=q+(n+1) by omega]
        exact thick_mul hg hb)
  let v := (f.restrictScalars E).domRestrict (slot I J x n)
  have he : slot I (Ideal.span {g} * J) x (n+q) ≤ LinearMap.range v := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨a,ha,rfl⟩ := Ideal.mem_span_singleton_mul.mp hp
    exact ⟨⟨_,slot_mem _ ha⟩,rfl⟩
  exact (Submodule.finrank_mono he).trans v.finrank_range_le
theorem jet_step (I J : Ideal (MvPolynomial σ E)) (hg : g ∈ thick x q) (n : ℕ) :
    jetLength I J x (n+q) ≤
    jetLength (I ⊔ Ideal.span {g} * J) J x (n+q) + jetLength I J x n := by
  have he : I ⊔ Ideal.span {g} * J ⊔ J = I ⊔ J := by
    rw [sup_assoc,sup_eq_right.mpr (show Ideal.span {g} * J ≤ J from Ideal.mul_le_right)]
  have h1 := split_jet I J x (n+q)
  have h2 := split_jet I (Ideal.span {g} * J) x (n+q)
  have h3 := split_jet (I ⊔ Ideal.span {g} * J) J x (n+q)
  rw [he] at h3
  have h4 := jet_mul I J hg n
  omega
end Dew71
end
end

/- AtlasDewParameters71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
def cutList : List (MvPolynomial σ E) → Ideal (MvPolynomial σ E)
  | [] => ⊥
  | g::L => Ideal.span {g} ⊔ cutList L
theorem jet_parameters (hq : 0 < q) (L : List (MvPolynomial σ E))
    (hg : ∀ g ∈ L,g ∈ thick x q)
    (h : Cap (jetLength (I ⊔ cutList L * J) J x) 0 a) :
    Cap (jetLength I J x) L.length
      (a / (q^L.length * (Nat.factorial L.length:ℚ))) := by
  induction L generalizing I with
  | nil =>
    simpa [cutList] using h
  | cons g L ih =>
    rw [cutList,Ideal.sup_mul,←sup_assoc] at h
    have hh := ih (fun f hf => hg f (List.mem_cons_of_mem _ hf)) h
    rw [List.length_cons]
    apply accumulate (jet_step I J (hg g (by simp))) _ hq (Nat.succ_pos _)
      (c := a / (q^L.length * (Nat.factorial L.length:ℚ)))
    · rw [pow_succ,Nat.factorial_succ,Nat.cast_mul]
      have hp : (q:ℚ) ≠ 0 := by positivity
      have hL : (L.length+1:ℕ) ≠ 0 := Nat.succ_ne_zero _
      have hL' : ((L.length+1:ℕ):ℚ) ≠ 0 := by exact_mod_cast hL
      have hv : (Nat.factorial L.length:ℚ) ≠ 0 := by positivity
      apply le_of_eq
      field_simp
    · exact hh
theorem jet_parameters_full (hp : P.IsPrime) (hd : dim P = d) (hJ : ¬ J ≤ P) (hd' : 0 < d)
    (hq : 0 < q) (L : List (MvPolynomial σ E)) (hl : L.length = d)
    (hg : ∀ g ∈ L,g ∈ thick x q)
    (h : Cap (jetLength (P ⊔ cutList L * J) J x) 0 a) :
    Cap (localSize P x) d (a / (q^d * (Nat.factorial d:ℚ))) := by
  obtain ⟨g,hgJ,hgP⟩ := Set.not_subset.mp hJ
  have h' : dim (P ⊔ J) < d := by
    have ht : P ⊔ Ideal.span {g} ≤ P ⊔ J :=
      sup_le_sup_left ((Ideal.span_singleton_le_iff_mem _).mpr hgJ) P
    have hc : dim (P ⊔ J) ≤ dim P - 1 :=
      (natDegree_affineHilbertPolynomial_le_of_le ht).trans (cut_drop hp hgP)
    omega
  have hi := jet_parameters hq L hg h
  rw [hl] at hi
  refine Cap.plus (c:=0) (F:=localSize (P ⊔ J) x) (G:=jetLength P J x)
    (fun n => (split_jet P J x n).le) ?_ hi (by simp)
  refine cap_raise (c := (affineHilbertPolynomial (P ⊔ J)).leadingCoeff) ?_ h' (le_refl 0)
  refine ⟨affineHilbertPolynomial (P ⊔ J),le_rfl,le_rfl,?_⟩
  filter_upwards [eventually_eval_affineHilbertPolynomial (P ⊔ J)] with n hn
  rw [hn]
  exact_mod_cast local_hilbert (P ⊔ J) x n
end Dew71
end
end

/- AtlasDewSpot71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
def lands (P J : Ideal (MvPolynomial σ E)) (x : σ → E) (t : ℕ) :=
  P ⊔ thick x t * J
def spot (P J : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E))
    (x : σ → E) (t : ℕ) :=
  (Ideal.Quotient.mkₐ E (lands P J x t)).toLinearMap.domRestrict V
def spotRank (P J : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E))
    (x : σ → E) (t : ℕ) :=
  Module.finrank E (LinearMap.range (spot P J V x t))
structure Separates (P J : Ideal (MvPolynomial σ E))
    (V : Submodule E (MvPolynomial σ E)) (T : Finset ι) (u : ι → σ → E) (t : ℕ) : Prop where
  included : V ≤ J.restrictScalars E
  split : ∀ z ∈ T,∀ p ∈ J,∃ v ∈ V,p-v ∈ lands P J (u z) t ∧
    ∀ y ∈ T,y ≠ z → v ∈ lands P J (u y) t
variable [FiniteDimensional E V]
theorem Separates.total (h : Separates P J V T u t) :
    (∑ z ∈ T, spotRank P J V (u z) t) ≤ Module.finrank E V := by
  let f (z : T) := spot P J V (u z) t
  let F := LinearMap.pi fun z => (f z).rangeRestrict
  have hs : Function.Surjective F := by
    intro a
    have he (z : T) : ∃ v : V, (f z).rangeRestrict v = a z ∧
        ∀ y : T,y ≠ z → (f y).rangeRestrict v = 0 := by
      obtain ⟨p,hp'⟩ := (a z).property
      have hp : (f z).rangeRestrict p = a z := Subtype.ext hp'
      obtain ⟨v,hv,hz,hy⟩ := h.split z z.property p (h.included p.property)
      refine ⟨⟨v,hv⟩,?_,?_⟩
      · rw [←hp]
        exact Subtype.ext (Ideal.Quotient.eq.mpr hz).symm
      · intro y hn
        exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr
          (hy y y.property (fun hh => hn (Subtype.ext hh))))
    choose v hv hw using he
    refine ⟨∑ z : T,v z,?_⟩
    funext z
    change (f z).rangeRestrict _ = _
    rw [map_sum,sum_eq_single z]
    · exact hv _
    · exact fun y _ hn => hw _ _ (Ne.symm hn)
    · simp
  let _ : ∀ z : T, Module.Free E (LinearMap.range (f z)) := fun z => inferInstance
  let _ : ∀ z : T, Module.Finite E (LinearMap.range (f z)) := fun z => inferInstance
  have hh := LinearMap.finrank_le_finrank_of_surjective hs
  rw [Module.finrank_pi_fintype] at hh
  rw [←sum_coe_sort]
  exact hh
theorem Separates.one (h : Separates P J V T u t) {z : ι} (hz : z ∈ T)
    (hi : lands P J (u z) t ≤ I ⊔ thick (u z) (n+1)) :
    jetLength I J (u z) n ≤ spotRank P J V (u z) t := by
  let A := spot P J V (u z) t
  let B := (Ideal.Quotient.factorₐ E hi).toLinearMap.domRestrict (LinearMap.range A)
  have he : slot I J (u z) n ≤ LinearMap.range B := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp hy
    obtain ⟨v,hv,he,_⟩ := h.split z hz p hp
    exact ⟨A.rangeRestrict ⟨v,hv⟩,(Ideal.Quotient.eq.mpr (hi he)).symm⟩
  exact (Submodule.finrank_mono he).trans B.finrank_range_le
end Dew71
end
end

/- AtlasDewSpotCost71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
def Sourced (P : Ideal (MvPolynomial σ E)) (x : σ → E) (d q t : ℕ) : Prop :=
  ∃ L : List (MvPolynomial σ E), L.length = d ∧
    (∀ g ∈ L,g ∈ thick x q) ∧ ∀ n, thick x t ≤ P ⊔ cutList L ⊔ thick x (n+1)
theorem cap_load {a : ι → ℚ} (h : ∀ z ∈ T,Cap (localSize P (u z)) d (a z)) :
    Cap (load P T u (fun _ => 1)) d (∑ z ∈ T,a z) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨0,by simp,by simp,?_⟩
    simp [load]
  | @insert z T hz ih =>
    rw [sum_insert hz]
    exact Cap.plus (fun n => by simp [load,hz]) (h z (mem_insert_self ..))
      (ih fun y hy => h y (mem_insert_of_mem hy)) le_rfl
variable [FiniteDimensional E V]
theorem Separates.cost (h : Separates P J V T u t)
    (hp : P.IsPrime) (hd : dim P = d) (hd' : 0 < d) (hJ : ¬ J ≤ P) (hq : 0 < q)
    (hs : ∀ z ∈ T,Sourced P (u z) d q t) :
    Cap (load P T u (fun _ => 1)) d
      (Module.finrank E V / ((q:ℚ)^d * (Nat.factorial d:ℚ))) := by
  let c (z : ι) := (spotRank P J V (u z) t:ℚ) / (q^d * (Nat.factorial d:ℚ))
  have hb : (∑ z ∈ T,c z) ≤
      Module.finrank E V / ((q:ℚ)^d * (Nat.factorial d:ℚ)) := by
    unfold c
    rw [←sum_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast h.total
  refine cap_mono (cap_load ?_) (fun _ => le_rfl) hb
  intro z hz
  obtain ⟨L,hl,hg,he⟩ := hs z hz
  apply jet_parameters_full hp hd hJ hd' hq L hl hg
  refine ⟨Polynomial.C (spotRank P J V (u z) t:ℚ),by simp,by simp,?_⟩
  filter_upwards with n
  rw [Polynomial.eval_C]
  apply Nat.cast_le.mpr
  apply h.one hz
  refine sup_le (le_sup_left.trans le_sup_left) ?_
  have hh := Ideal.mul_mono (he n) (le_refl J)
  rw [Ideal.sup_mul,Ideal.sup_mul] at hh
  exact hh.trans (sup_le_sup (sup_le_sup Ideal.mul_le_left le_rfl) Ideal.mul_le_left)
end Dew71
end
end

/- AtlasDewReduced71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
theorem cutList_power {L : List (MvPolynomial σ E)} (h : 0 < L.length) (q : ℕ) :
    cutList L ^ (L.length*q) ≤ cutList (L.map (fun g => g^q)) := by
  induction L with
  | nil => simp at h
  | cons g L ih =>
    rw [List.map_cons,List.length_cons,Nat.succ_mul,add_comm,cutList,cutList]
    by_cases h' : L.length = 0
    · have hL := List.length_eq_zero_iff.mp h'
      subst L
      simp [cutList,Ideal.span_singleton_pow]
    refine Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le_sup ?_ (ih (by omega)))
    rw [Ideal.span_singleton_pow]
theorem reduced_once (hA : A ≤ D) (h : D^(t+1) ≤ P ⊔ A*D^t ⊔ D^(t+2)) (i : ℕ) :
    D^(t+i) ≤ P ⊔ A^i ⊔ D^(t+i+1) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have he : D^(t+i.succ) = D^(t+1) * D^i := by rw [←pow_add];congr 1;omega
    rw [he]
    have hh := Ideal.mul_mono h (le_refl (D^i))
    rw [Ideal.sup_mul,Ideal.sup_mul,mul_assoc,←pow_add D t i,←pow_add D (t+2) i] at hh
    refine hh.trans (sup_le (sup_le (Ideal.mul_le_left.trans
      (le_sup_left.trans le_sup_left)) ?_) ?_)
    · have hu := Ideal.mul_mono (le_refl A) ih
      rw [Ideal.mul_sup,Ideal.mul_sup,←pow_succ'] at hu
      refine hu.trans (sup_le (sup_le (Ideal.mul_le_right.trans
        (le_sup_left.trans le_sup_left)) (le_sup_right.trans le_sup_left)) ?_)
      exact (Ideal.mul_mono hA (le_refl (D^(t+i+1)))).trans (by
        rw [←pow_succ',show t+i+1+1=t+i.succ+1 by omega];exact le_sup_right)
    · rw [show t+2+i=t+i.succ+1 by omega];exact le_sup_right
theorem thicken_lift (h : D^t ≤ A ⊔ D^(t+1)) (i : ℕ) : D^t ≤ A ⊔ D^i := by
  by_cases hi : i ≤ t
  · exact (Ideal.pow_le_pow_right hi).trans le_sup_right
  suffices ∀ j, D^t ≤ A ⊔ D^(t+j) from by simpa [Nat.add_sub_cancel' ((lt_of_not_ge hi).le)] using this (i-t)
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := Ideal.mul_mono h (le_refl (D^j))
    rw [Ideal.sup_mul,←pow_add,←pow_add] at hh
    refine ih.trans (sup_le le_sup_left (hh.trans ?_))
    rw [show t+1+j=t+j.succ by omega]
    exact sup_le_sup Ideal.mul_le_left le_rfl
end Dew71
end
end

/- AtlasDewReducedBy71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
def ReducedBy (P : Ideal (MvPolynomial σ E)) (x : σ → E) (d t : ℕ) : Prop :=
  ∃ L : List (MvPolynomial σ E),L.length = d ∧ cutList L ≤ thick x 1 ∧
    (thick x 1)^(t+1) ≤ P ⊔ cutList L * (thick x 1)^t ⊔ (thick x 1)^(t+2)
theorem cutList_sub {L : List (MvPolynomial σ E)} (h : cutList L ≤ A)
    {g : MvPolynomial σ E} (hg : g ∈ L) : g ∈ A := by
  induction L with
  | nil => simp at hg
  | cons g' L ih =>
    rw [cutList,sup_le_iff] at h
    rcases List.mem_cons.mp hg with he|hh
    · subst g'
      exact h.1 (Ideal.mem_span_singleton_self _)
    · exact ih h.2 hh
theorem ReducedBy.sourced (h : ReducedBy P x d t) (hd : 0 < d)
    (q : ℕ) {m : ℕ} (hm : t+d*q ≤ m) : Sourced P x d q m := by
  obtain ⟨L,rfl,hl,hred⟩ := h
  refine ⟨L.map (fun g => g^q),List.length_map _,?_,?_⟩
  · intro g hg
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
    exact thick_pow x q (Ideal.pow_mem_pow (cutList_sub hl hf) _)
  intro n
  have hh := reduced_once hl hred (L.length*q)
  rw [thick_eq_pow x m,thick_eq_pow x (n+1)]
  exact (Ideal.pow_le_pow_right hm).trans ((thicken_lift hh (n+1)).trans
    (sup_le_sup (sup_le_sup le_rfl (cutList_power hd q)) le_rfl))
end Dew71
end
end

/- AtlasDewSmaller71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {F : Type} [AddCommGroup F] [Module E F] {U : Submodule E F}
  [FiniteDimensional E U] {π : MvPolynomial σ E →ₗ[E] F}
theorem Separates.smaller (h : Separates P J V T u t)
    (hπ : LinearMap.ker π ≤ P.restrictScalars E)
    (hv : ∀ p ∈ V,π p ∈ U) :
    ∃ W : Submodule E (MvPolynomial σ E), FiniteDimensional E W ∧
      Module.finrank E W ≤ Module.finrank E U ∧ Separates P J W T u t := by
  let f := π.domRestrict V
  let hU : LinearMap.range f ≤ U := by
    rintro _ ⟨p,rfl⟩
    exact hv p p.property
  let _ := Submodule.finiteDimensional_of_le hU
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let w := V.subtype.comp g
  refine ⟨LinearMap.range w,inferInstance,w.finrank_range_le.trans
    (Submodule.finrank_mono hU),?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact h.included (g p).property
  intro z hz p hp
  obtain ⟨v,hv,hz',hy⟩ := h.split z hz p hp
  let y := f.rangeRestrict ⟨v,hv⟩
  have hw : v-w y ∈ P := by
    apply hπ
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    have he : f.rangeRestrict (g y) = y := DFunLike.congr_fun hg y
    exact congrArg Subtype.val he.symm
  refine ⟨w y,LinearMap.mem_range_self _ _,?_,?_⟩
  · have hh := Ideal.add_mem (lands P J (u z) t) hz' (Ideal.mem_sup_left hw)
    rwa [sub_add_sub_cancel] at hh
  · intro z' hz' hn
    have hh := Ideal.sub_mem (lands P J (u z') t) (hy _ hz' hn) (Ideal.mem_sup_left hw)
    rwa [sub_sub_cancel] at hh
end Dew71
end
end

/- AtlasDewDensity71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
def Covered (P : Ideal (MvPolynomial σ E)) (T : Finset ι) (u : ι → σ → E)
    (F : ℕ → ℕ) : Prop :=
  ∃ l : ℕ,∀ t n : ℕ,10*t+l ≤ n →
    ∃ (J : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E)),
      ¬ J ≤ P ∧ FiniteDimensional E V ∧ Module.finrank E V ≤ F n ∧ Separates P J V T u t
theorem Covered.mass {F : ℕ → ℕ} (h : Covered P T u F)
    (hp : P.IsPrime) (hd : dim P = d) (hd' : 0 < d)
    (hs : ∀ z ∈ T,∃ t,ReducedBy P (u z) d t)
    (hF : Cap F d a) (hb : a*((10*d+1:ℕ):ℚ)^d < b*(d.factorial:ℚ)) :
    Cap (load P T u (fun _ => 1)) d b := by
  obtain ⟨l,hl⟩ := h
  let r := 10*d+1
  let c : ℚ := b*(d.factorial:ℚ)/(r:ℚ)^d
  have hr : 0 < r := Nat.succ_pos _
  have hc : a < c := (lt_div_iff₀ (by positivity : 0 < (r:ℚ)^d)).mpr hb
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hF.strict hc)
  choose! m hm using hs
  let L := T.sup m
  let q := 10*L+l+N+1
  have hq : 0 < q := Nat.succ_pos _
  have hq' : N ≤ r*q := (show N ≤ q by unfold q;omega).trans (Nat.le_mul_of_pos_left _ hr)
  have hq'' : 10*(L+d*q)+l ≤ r*q := by
    unfold r
    rw [add_mul,one_mul,mul_add,mul_assoc]
    unfold q
    omega
  obtain ⟨J,V,hJ,hV,hw,hsep⟩ := hl _ _ hq''
  have hrank := (hsep.cost hp hd hd' hJ hq (fun z hz =>
    (hm z hz).sourced hd' q (Nat.add_le_add_right (le_sup hz) _)))
  refine cap_mono hrank (fun _ => le_rfl) ?_
  rw [div_le_iff₀ (by positivity : 0 < (q:ℚ)^d * d.factorial)]
  refine (show (Module.finrank E V:ℚ) ≤ F (r*q) by exact_mod_cast hw).trans
    ((hN _ hq').le.trans (le_of_eq ?_))
  rw [Nat.cast_mul,mul_pow]
  unfold c
  have hR : (r:ℚ)^d ≠ 0 := by positivity
  field_simp
end Dew71
end
end

/- AtlasDewCoordinates71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E] [Finite σ]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
def offset (x : σ → E) (i : σ) := MvPolynomial.X i - C (x i)
theorem offset_mem (x : σ → E) (i : σ) : offset x i ∈ thick x 1 := by
  rw [thick_one]
  simp [offset]
theorem point_le (h : ∀ i,offset x i ∈ A) : thick x 1 ≤ A := by
  have he (p : MvPolynomial σ E) : p - C (eval x p) ∈ A := by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      rw [map_add,map_add,add_sub_add_comm]
      exact Ideal.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul,eval_X,map_mul,show p*MvPolynomial.X i-C (eval x p)*C (x i) =
        (p-C (eval x p))*MvPolynomial.X i + C (eval x p)*offset x i by unfold offset;ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (h i))
  intro p hp
  rw [thick_one,aeval_eq_eval] at hp
  simpa [hp] using he p
theorem linear_point (j : σ) (h : ∀ i,i ≠ j → offset x i ∈ A)
    (h₂ : (thick x 1)^2 ≤ A) (p : MvPolynomial σ E) :
    p-C (eval x p)-C (eval x (pderiv j p))*offset x j ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add,map_add,map_add,map_add,map_add,add_mul,add_sub_add_comm,
      add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have hx : offset x j * offset x i ∈ A := by
      apply h₂
      rw [sq]
      exact Ideal.mul_mem_mul (offset_mem _ _) (offset_mem _ _)
    have h' : (p-C (eval x p))*MvPolynomial.X i -
        C (eval x (pderiv j p))*C (x i)*offset x j ∈ A := by
      have hh := Ideal.add_mem _ (Ideal.mul_mem_right (MvPolynomial.X i) _ hp)
        (Ideal.mul_mem_left _ (C (eval x (pderiv j p))) hx)
      convert hh using 1
      unfold offset
      ring
    rw [map_mul,eval_X,map_mul,pderiv_mul]
    by_cases hi : i = j
    · subst i
      simpa only [pderiv_X_self,mul_one,map_add,map_mul,eval_X,
        add_mul,sub_mul] using (show
        p*MvPolynomial.X j-C (eval x p)*C (x j)-
          (C (eval x (pderiv j p))*C (x j)+C (eval x p))*offset x j ∈ A by
          convert h' using 1;unfold offset;ring)
    · rw [pderiv_X_of_ne hi,mul_zero,add_zero,map_mul,eval_X,map_mul]
      convert Ideal.add_mem _ h' (Ideal.mul_mem_left _ (C (eval x p)) (h i hi)) using 1
      unfold offset
      ring
end Dew71
end
end

/- AtlasDewForms71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
def forms (V : Submodule E (MvPolynomial σ E)) := Ideal.span (↑V : Set (MvPolynomial σ E))
theorem forms_mem (h : g ∈ V) : g ∈ forms V := Ideal.subset_span h
theorem forms_le : forms V ≤ J ↔ V ≤ J.restrictScalars E :=
  Ideal.span_le
theorem forms_mono (h : V ≤ W) : forms V ≤ forms W :=
  forms_le.mpr fun _ hv => forms_mem (h hv)
theorem forms_mul (V W : Submodule E (MvPolynomial σ E)) :
    forms (V*W) = forms V * forms W := by
  refine le_antisymm (forms_le.mpr ?_) ?_
  · intro p hp
    change p ∈ forms V * forms W
    exact Submodule.mul_induction_on hp
      (fun a ha b hb => Ideal.mul_mem_mul (forms_mem ha) (forms_mem hb))
      (fun a b ha hb => Ideal.add_mem _ ha hb)
  · change Submodule.span (MvPolynomial σ E) (↑V : Set (MvPolynomial σ E)) *
      Submodule.span (MvPolynomial σ E) (↑W : Set (MvPolynomial σ E)) ≤ _
    rw [Submodule.span_mul_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact forms_mem (Submodule.mul_mem_mul ha hb)
theorem forms_pow (V : Submodule E (MvPolynomial σ E)) (n : ℕ) :
    forms (V^n) = forms V ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,Ideal.one_eq_top]
    exact (Ideal.eq_top_iff_one _).mpr (forms_mem (Submodule.one_le.mp le_rfl))
  | succ n ih => rw [pow_succ,pow_succ,forms_mul,ih]
theorem forms_lift (x : σ → E) (h : g ∈ forms V) :
    ∃ v ∈ V,g-v ∈ thick x 1 * forms V := by
  induction h using Submodule.span_induction with
  | mem p hp => exact ⟨p,hp,by simp⟩
  | zero => exact ⟨0,zero_mem _,by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨a,ha,hpa⟩ := hp
    obtain ⟨b,hb,hqb⟩ := hq
    exact ⟨a+b,add_mem ha hb,by rw [add_sub_add_comm];exact add_mem hpa hqb⟩
  | smul r p hp ih =>
    obtain ⟨a,ha,he⟩ := ih
    refine ⟨eval x r • a,V.smul_mem _ ha,?_⟩
    have hr : r-C (eval x r) ∈ thick x 1 := by rw [thick_one,aeval_eq_eval];simp
    rw [smul_eq_mul,Algebra.smul_def,MvPolynomial.algebraMap_eq,
      show r*p-C (eval x r)*a=(r-C (eval x r))*p+C (eval x r)*(p-a) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_mul hr hp) (Ideal.mul_mem_left _ _ he)
end Dew71
end
end

/- AtlasDewApprox71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
variable {A' B' C' : Ideal (MvPolynomial σ E)}
structure LocalGen (P D A J : Ideal (MvPolynomial σ E)) : Prop where
  first : A ≤ P ⊔ J ⊔ D*A
  sub : J ≤ P ⊔ A
theorem below_mul (h : J ≤ P ⊔ A) (D : Ideal (MvPolynomial σ E)) :
    D*J ≤ P ⊔ D*A := by
  have hh := Ideal.mul_mono (le_refl D) h
  rw [Ideal.mul_sup] at hh
  exact hh.trans (sup_le_sup Ideal.mul_le_right le_rfl)
theorem LocalGen.refl (P D A : Ideal (MvPolynomial σ E)) : LocalGen P D A A :=
  ⟨le_sup_right.trans le_sup_left,le_sup_right⟩
theorem LocalGen.trans (h : LocalGen P D A' B') (g : LocalGen P D B' C') :
    LocalGen P D A' C' := by
  refine ⟨h.first.trans (sup_le (sup_le (le_sup_left.trans le_sup_left)
    (g.first.trans (sup_le le_sup_left ?_))) le_sup_right),
    g.sub.trans (sup_le le_sup_left h.sub)⟩
  exact (below_mul h.sub D).trans (sup_le_sup le_sup_left le_rfl)
theorem LocalGen.left (h : LocalGen P D A' B') (I : Ideal (MvPolynomial σ E)) :
    LocalGen P D (I*A') (I*B') := by
  have hh := Ideal.mul_mono (le_refl I) h.first
  rw [Ideal.mul_sup,Ideal.mul_sup,mul_left_comm I D] at hh
  exact ⟨hh.trans (sup_le_sup (sup_le_sup Ideal.mul_le_right le_rfl) le_rfl),
    below_mul h.sub I⟩
theorem LocalGen.right (h : LocalGen P D A' B') (I : Ideal (MvPolynomial σ E)) :
    LocalGen P D (A'*I) (B'*I) := by
  rw [mul_comm _ I,mul_comm _ I]
  exact h.left I
theorem LocalGen.mul (h : LocalGen P D A' B') (g : LocalGen P D I J) :
    LocalGen P D (A'*I) (B'*J) :=
  (h.right _).trans (g.left _)
theorem LocalGen.pow (h : LocalGen P D A' B') (r : ℕ) :
    LocalGen P D (A'^r) (B'^r) := by
  induction r with
  | zero => rw [pow_zero,pow_zero];exact LocalGen.refl ..
  | succ r ih => rw [pow_succ,pow_succ];exact ih.mul h
theorem LocalGen.layer (h : LocalGen P D (D*J^(l+1)) (A*J^l))
    (hn : l ≤ n) (r : ℕ) :
    LocalGen P D (D^r * J^(n+r)) (A^r * J^n) := by
  induction r with
  | zero => simp;exact LocalGen.refl ..
  | succ r ih =>
    have hr := h.right (D^r*J^(n+r-l))
    have e₁ : D*J^(l+1)*(D^r*J^(n+r-l)) = D^(r+1)*J^(n+r.succ) := by
      rw [mul_mul_mul_comm,←pow_succ',←pow_add,show l+1+(n+r-l)=n+r.succ by omega]
    have e₂ : A*J^l*(D^r*J^(n+r-l)) = A*(D^r*J^(n+r)) := by
      rw [mul_mul_mul_comm,←pow_add,show l+(n+r-l)=n+r by omega,mul_assoc]
    rw [e₁,e₂] at hr
    rw [pow_succ' A,mul_assoc A]
    exact hr.trans (ih.left A)
theorem LocalGen.lift (h : LocalGen P (thick x 1) A (forms W)) (hg : g ∈ A) :
    ∃ v ∈ W, g-v ∈ P ⊔ thick x 1 * A := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp (h.first hg)
  obtain ⟨p,hp,u,hu,rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨v,hv,he⟩ := forms_lift x hu
  refine ⟨v,hv,?_⟩
  rw [show p+u+b-v=p+(u-v)+b by ring]
  exact add_mem (add_mem (Ideal.mem_sup_left hp) (below_mul h.sub _ he))
    (Ideal.mem_sup_right hb)
end Dew71
end
end

/- AtlasDewLayer71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
variable {z : ι} {k i : ℕ} {A' B' : Ideal (MvPolynomial σ E)}
theorem below_product (h : I ≤ P ⊔ A') (h' : J ≤ P ⊔ B') :
    I * J ≤ P ⊔ A'*B' := by
  refine (below_mul h' _).trans (sup_le le_sup_left ?_)
  rw [mul_comm I,mul_comm A']
  exact below_mul h _
theorem below_power (h : I ≤ P ⊔ A') (r : ℕ) : I^r ≤ P ⊔ A'^r := by
  induction r with
  | zero => rw [pow_zero,pow_zero];exact le_sup_right
  | succ r ih => rw [pow_succ,pow_succ];exact below_product ih h
structure Layered (P : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E))
    (T : Finset ι) (u : ι → σ → E) (z : ι) (l : ℕ)
    (U B : Submodule E (MvPolynomial σ E)) : Prop where
  small : U ≤ V
  large : B ≤ V^155610
  point : LocalGen P (thick (u z) 1) (thick (u z) 1*forms V^(l+1)) (forms U*forms V^l)
  block : LocalGen P (thick (u z) 1) (forms V^155610) (forms B)
  rest : ∀ y ∈ T,y ≠ z → forms B ≤ lands P (forms V^155610) (u y) 17290
variable (h : Layered P V T u z l U B)
include h
theorem Layered.approx (hn : l + i + 155610*k ≤ n) :
    LocalGen P (thick (u z) 1) (thick (u z) 1 ^ i * forms V^n)
      (forms (U^i * V^(n-i-155610*k) * B^k)) := by
  have hh := (h.point.layer (n:=n-i-155610*k) (by omega) i).mul (h.block.pow k)
  rw [←pow_mul,mul_assoc,←pow_add,show n-i-155610*k+i+155610*k=n by omega] at hh
  rw [forms_mul,forms_mul,forms_pow,forms_pow,forms_pow]
  exact hh
theorem Layered.sub (hn : l + i + 155610*k ≤ n) :
    U^i * V^(n-i-155610*k) * B^k ≤ V^n := by
  have hh := mul_le_mul' (mul_le_mul' (pow_le_pow_left' h.small i)
    (le_refl (V^(n-i-155610*k)))) (pow_le_pow_left' h.large k)
  rwa [←pow_mul,←pow_add,←pow_add,show i+(n-i-155610*k)+155610*k=n by omega] at hh
theorem Layered.other (hn : l + i + 155610*k ≤ n) (ht : t ≤ 17290*k)
    (y : ι) (hy : y ∈ T) (h' : y ≠ z) :
    forms (U^i * V^(n-i-155610*k) * B^k) ≤ lands P (forms V^n) (u y) t := by
  have hb := below_power (h.rest y hy h') k
  rw [mul_pow,←pow_mul,thick_eq_pow (u y),←pow_mul,←thick_eq_pow] at hb
  have hs := forms_mono (mul_le_mul' (pow_le_pow_left' h.small i)
    (le_refl (V^(n-i-155610*k))))
  rw [←pow_add,forms_pow] at hs
  rw [forms_mul,forms_pow B]
  have hh := below_product (hs.trans (le_sup_right (a:=P))) hb
  rw [mul_left_comm,←pow_add,show i+(n-i-155610*k)+155610*k=n by omega] at hh
  exact hh.trans (sup_le_sup le_rfl (Ideal.mul_mono (thick_anti _ ht) le_rfl))
end Dew71
end
end

/- AtlasDewSeparation71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
variable {z : ι} {k i : ℕ} {A' B' : Ideal (MvPolynomial σ E)}
theorem Layered.lift (h : Layered P V T u z l U B)
    (hn : l + t + 155610*k ≤ n) (ht : t ≤ 17290*k)
    (j : ℕ) (hi : i+j=t)
    (hg : g ∈ thick (u z) 1 ^ i * forms V^n) :
    ∃ p ∈ V^n,g-p ∈ lands P (forms V^n) (u z) t ∧
      ∀ y ∈ T,y ≠ z → p ∈ lands P (forms V^n) (u y) t := by
  induction j generalizing i g with
  | zero =>
    have he : i = t := by omega
    rw [he,←thick_eq_pow] at hg
    exact ⟨0,zero_mem _,by rw [sub_zero];exact Ideal.mem_sup_right hg,
      fun _ _ _ => zero_mem _⟩
  | succ j ih =>
    have hl : l+i+155610*k ≤ n := by omega
    obtain ⟨p,hp,he⟩ := (h.approx hl).lift hg
    rw [←mul_assoc,←pow_succ'] at he
    obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp he
    obtain ⟨w,hw,he',hy⟩ := ih (i:=i+1) (by omega) hb
    refine ⟨p+w,add_mem (h.sub hl hp) hw,?_,?_⟩
    · rw [←sub_sub,←hab,add_sub_assoc]
      exact add_mem (Ideal.mem_sup_left ha) he'
    · intro y hyt hyz
      exact add_mem (h.other hl ht y hyt hyz (forms_mem hp)) (hy y hyt hyz)
theorem Layered.separate (h : ∀ z ∈ T,∃ l U B,Layered P V T u z l U B) :
    ∃ L : ℕ,∀ t n : ℕ,10*t+L ≤ n → Separates P (forms V ^ n) (V^n) T u t := by
  choose! l U B h' using h
  let a := T.sup l
  refine ⟨a+155610,fun t n hn => ⟨forms_le.mp (forms_pow V n).le,?_⟩⟩
  intro z hz p hp
  let k := t/17290+1
  have ht : t ≤ 17290*k := by unfold k;omega
  have hl : l z ≤ a := le_sup hz
  have hk : l z+t+155610*k ≤ n := by
    have hv : 155610*k ≤ 9*t+155610 := by
      unfold k
      rw [mul_add,mul_one]
      exact Nat.add_le_add_right ((show 155610*(t/17290) = 9*(17290*(t/17290))
        by rw [←mul_assoc,show 9*17290=155610 by decide]).trans_le (Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))) _
    generalize (155610*k) = b at hv ⊢
    generalize (155610:ℕ) = c at hv hn
    omega
  have hh : p ∈ thick (u z) 1 ^ 0 * forms V ^ n := by simpa using hp
  exact (h' z hz).lift hk ht t (zero_add _) hh
end Dew71
end
end

/- AtlasDewPicks71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
variable {z : ι} {k i : ℕ} {A' B' : Ideal (MvPolynomial σ E)}
variable {κ : Type} [DecidableEq κ] {F : κ → MvPolynomial σ E}
  {s b c : Finset κ} {e : κ} {f : Set (MvPolynomial σ E)}
theorem forms_span (f : Set (MvPolynomial σ E)) :
    forms (Submodule.span E f) = Ideal.span f := by
  exact le_antisymm (forms_le.mpr (Submodule.span_le.mpr Ideal.subset_span))
    (Ideal.span_le.mpr fun _ hp => forms_mem (Submodule.subset_span hp))
def picked (F : κ → MvPolynomial σ E) (s : Finset κ) (n : ℕ) :=
  {p | ∃ b ⊆ s,b.card=n ∧ (∏ i ∈ b,F i)=p}
def picks (F : κ → MvPolynomial σ E) (s : Finset κ) (n : ℕ) :=
  Submodule.span E (picked F s n)
theorem picks_sub (hF : ∀ i,F i ∈ V) (s : Finset κ) (n : ℕ) :
    picks F s n ≤ V^n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b,hb,rfl,rfl⟩
  clear hb
  induction b using Finset.induction_on with
  | empty => simp [Submodule.one_le.mp (le_refl (1 : Submodule E (MvPolynomial σ E)))]
  | @insert i b hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact Submodule.mul_mem_mul (hF _) ih
theorem picks_insert (he : e ∈ s) (n : ℕ) :
    Ideal.span {F e} * forms (picks F (s.erase e) n) ≤ forms (picks F s (n+1)) := by
  rw [picks,forms_span,picks,forms_span]
  change Submodule.span (MvPolynomial σ E) {F e} *
    Submodule.span (MvPolynomial σ E) _ ≤ _
  rw [Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,p,⟨b,hb,rfl,rfl⟩,rfl⟩
  obtain rfl := Set.mem_singleton_iff.mp ha
  have hn : e ∉ b := fun h => notMem_erase _ _ (hb h)
  exact Ideal.subset_span ⟨insert e b,insert_subset he (hb.trans (erase_subset ..)),
    card_insert_of_notMem hn,prod_insert hn⟩
theorem pick_unit (F : κ → MvPolynomial σ E) (s : Finset κ) :
    forms (picks F s 0) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  exact forms_mem (Submodule.subset_span ⟨∅,empty_subset _,card_empty,prod_empty⟩)
end Dew71
end
end

/- AtlasDewPickGen71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
variable {z : ι} {k i : ℕ} {A' B' : Ideal (MvPolynomial σ E)}
variable {κ : Type} [DecidableEq κ] {F : κ → MvPolynomial σ E}
  {s b c : Finset κ} {e : κ} {f : Set (MvPolynomial σ E)}
def siteIdeal (F : κ → MvPolynomial σ E) (s : Finset κ) := Ideal.span (F '' (s : Set κ))
theorem siteIdeal_mul (h : ∀ e ∈ s,Ideal.span {F e} * J ≤ A) :
    siteIdeal F s * J ≤ A := by
  apply Ideal.mul_le.mpr
  intro a ha b hb
  induction ha using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i,hi,rfl⟩ := hp
    exact h i hi (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hb)
  | zero => simp
  | add p q _ _ hp hq => rw [add_mul];exact add_mem hp hq
  | smul r p _ hp => rw [smul_eq_mul,mul_assoc];exact Ideal.mul_mem_left _ _ hp
theorem picks_generate (hF : ∀ i,F i ∈ V)
    (h : ∀ c ⊆ s,s.card < c.card+n → forms V ≤ P ⊔ siteIdeal F c ⊔ D*forms V) :
    LocalGen P D (forms V ^ n) (forms (picks F s n)) := by
  refine ⟨?_,((forms_mono (picks_sub hF _ _)).trans (forms_pow V n).le).trans le_sup_right⟩
  induction n generalizing s with
  | zero => rw [pick_unit];simp
  | succ n ih =>
    have hh := Ideal.mul_mono (h s (Subset.refl _) (by omega)) (le_refl (forms V^n))
    rw [Ideal.sup_mul,Ideal.sup_mul,mul_assoc,←pow_succ'] at hh
    refine hh.trans (sup_le (sup_le (Ideal.mul_le_left.trans
      (le_sup_left.trans le_sup_left)) ?_) le_sup_right)
    apply siteIdeal_mul
    intro i hi
    have hs : ∀ c ⊆ s.erase i,(s.erase i).card < c.card+n →
        forms V ≤ P ⊔ siteIdeal F c ⊔ D*forms V := by
      intro c hc hn
      rw [card_erase_of_mem hi] at hn
      exact h c (hc.trans (erase_subset ..)) (by omega)
    have hm := Ideal.mul_mono (le_refl (Ideal.span {F i})) (ih hs)
    rw [Ideal.mul_sup,Ideal.mul_sup,mul_left_comm _ D] at hm
    refine hm.trans (sup_le_sup (sup_le_sup Ideal.mul_le_right (picks_insert hi n)) ?_)
    rw [pow_succ']
    exact Ideal.mul_mono le_rfl (Ideal.mul_mono
      ((Ideal.span_singleton_le_iff_mem _).mpr (forms_mem (hF i))) le_rfl)
end Dew71
end
end

/- AtlasDewPickVanish71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P I J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {ι : Type} {T : Finset ι} {u : ι → σ → E} {V : Submodule E (MvPolynomial σ E)}
variable {W U B : Submodule E (MvPolynomial σ E)} {l m r : ℕ}
variable {z : ι} {k i : ℕ} {A' B' : Ideal (MvPolynomial σ E)}
variable {κ : Type} [DecidableEq κ] {F : κ → MvPolynomial σ E}
  {s b c : Finset κ} {e : κ} {f : Set (MvPolynomial σ E)}
theorem product_vanish (hF : ∀ i,F i ∈ V) (h : ∀ i ∈ c,F i ∈ P ⊔ D * forms V)
    (b : Finset κ) :
    Ideal.span {∏ i ∈ b,F i} ≤ P ⊔ D^(b ∩ c).card * forms V^b.card := by
  induction b using Finset.induction_on with
  | empty => simp
  | @insert i b hi ih =>
    rw [prod_insert hi,←Ideal.span_singleton_mul_span_singleton,card_insert_of_notMem hi]
    by_cases hic : i ∈ c
    · have hn : i ∉ b ∩ c := fun h => hi (mem_inter.mp h).1
      rw [insert_inter_of_mem hic,card_insert_of_notMem hn,pow_succ',pow_succ' (forms V),
        mul_mul_mul_comm]
      exact below_product ((Ideal.span_singleton_le_iff_mem _).mpr (h i hic)) ih
    · rw [insert_inter_of_notMem hic,pow_succ',mul_left_comm]
      exact below_product ((Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mem_sup_right (forms_mem (hF _)))) ih
theorem picks_vanish (hF : ∀ i,F i ∈ V) (h : ∀ i ∈ c,F i ∈ P ⊔ D * forms V)
    (hb : ∀ b ⊆ s,b.card=n → t ≤ (b ∩ c).card) :
    forms (picks F s n) ≤ P ⊔ D^t * forms V^n := by
  rw [picks,forms_span,Ideal.span_le]
  rintro _ ⟨b,hs,rfl,rfl⟩
  apply (Ideal.span_singleton_le_iff_mem _).mp
  exact (product_vanish hF h b).trans (sup_le_sup le_rfl
    (Ideal.mul_mono (Ideal.pow_le_pow_right (hb b hs rfl)) le_rfl))
theorem siteIdeal_union (F : κ → MvPolynomial σ E) (s c : Finset κ) :
    siteIdeal F (s ∪ c) = siteIdeal F s ⊔ siteIdeal F c := by
  rw [siteIdeal,siteIdeal,siteIdeal,coe_union,Set.image_union,Ideal.span_union]
theorem omit_sites (h : forms V ≤ P ⊔ siteIdeal F (s ∪ c) ⊔ D*forms V)
    (hc : ∀ i ∈ c,F i ∈ P ⊔ D*forms V) :
    forms V ≤ P ⊔ siteIdeal F s ⊔ D*forms V := by
  have hh : siteIdeal F c ≤ P ⊔ D*forms V := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact hc _ hi
  rw [siteIdeal_union,←sup_assoc] at h
  exact h.trans (sup_le (sup_le le_sup_left (hh.trans (sup_le_sup le_sup_left le_rfl)))
    le_sup_right)
end Dew71
end
end

/- AtlasDewSites71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open ProximityPrize.Benchmark Koala73.Protocol MvPolynomial Finset Filter Koala73.Geometry
open scoped Classical Pointwise
variable {E σ : Type} [Field E]
  {P J D A : Ideal (MvPolynomial σ E)} {g : MvPolynomial σ E}
  {x : σ → E} {q t n d : ℕ} {a b : ℚ}
variable {f : Family} {T : Finset K} {u : K → σ → E}
  {V U : Submodule E (MvPolynomial σ E)} {z y : K} {F : I → MvPolynomial σ E}
structure Sites (f : Family) (P : Ideal (MvPolynomial σ E)) (V : Submodule E (MvPolynomial σ E))
    (T : Finset K) (u : K → σ → E) (F : I → MvPolynomial σ E) : Prop where
  labels : T ⊆ f.labels
  entry : ∀ i,F i ∈ V
  generate : ∀ z ∈ T,∀ c : Finset I,106532 ≤ c.card →
    forms V ≤ P ⊔ siteIdeal F c ⊔ thick (u z) 1*forms V
  dead : ∀ z ∈ T,∀ i ∈ f.misses z,F i ∈ P ⊔ thick (u z) 1*forms V
  point : ∀ z ∈ T,∃ l U,U ≤ V ∧
    LocalGen P (thick (u z) 1) (thick (u z) 1*forms V^(l+1)) (forms U*forms V^l)
theorem Family.many_misses (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hn : y ≠ z)
    (b : Finset I) (hb : b ⊆ f.hits z) (he : b.card=155610) :
    17290 ≤ (b ∩ f.misses y).card := by
  have hu : b ∩ f.hits y ⊆ f.hits z ∩ f.hits y := inter_subset_inter hb (Subset.refl _)
  have hh := (card_le_card hu).trans (f.pair_hits hz hy hn.symm)
  have ha := card_inter_add_card_sdiff b (f.hits y)
  rw [Family.misses,←sdiff_eq_inter_compl]
  omega
theorem Family.large_set (f : Family) (z : K) (c : Finset I) (hc : c ⊆ f.hits z)
    (hs : (f.hits z).card < c.card+155610) : 106532 ≤ (c ∪ f.misses z).card := by
  have hd : Disjoint c (f.hits z)ᶜ := Finset.disjoint_left.mpr fun _ hi hi' =>
    mem_compl.mp hi' (hc hi)
  rw [Family.misses,card_union_of_disjoint hd,card_compl,IRSProfile.card_index]
  omega
theorem Sites.separate (h : Sites f P V T u F) :
    ∃ L : ℕ,∀ t n : ℕ,10*t+L ≤ n → Separates P (forms V ^ n) (V^n) T u t := by
  apply Layered.separate
  intro z hz
  obtain ⟨l,U,hu,hg⟩ := h.point z hz
  obtain ⟨n,hn⟩ : ∃ n : ℕ,n=155610 := ⟨_,rfl⟩
  obtain ⟨t,ht⟩ : ∃ t : ℕ,t=17290 := ⟨_,rfl⟩
  refine ⟨l,U,picks F (f.hits z) n,hu,?_,hg,?_,?_⟩
  · rw [←hn]
    exact picks_sub h.entry (f.hits z) n
  · rw [←hn]
    exact picks_generate (n:=n) (s:=f.hits z) h.entry fun c hc hs =>
      omit_sites (h.generate z hz _ (f.large_set _ _ hc (by rwa [←hn]))) (h.dead z hz)
  · intro y hy h'
    rw [←hn,←ht,lands,thick_eq_pow]
    exact picks_vanish (n:=n) (s:=f.hits z) (t:=t) h.entry (h.dead y hy)
      (fun b hb he => by
        rw [ht]
        exact Family.many_misses (h.labels hz) (h.labels hy) h' b hb (he.trans hn))
end Dew71
end
end

/- AtlasDewKnock71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset
open scoped Classical Pointwise
variable {R : Type} [CommRing R]
  {A B C D F J «Z» : Ideal R} {q h : ℕ → R} {i j m n : ℕ}
def Kills (J C A «Z» : Ideal R) : Prop := ∃ r : ℕ,A^(r+1)*«Z» ≤ C*J^r
theorem Kills.mono (h : Kills J C A «Z») (hF : F ≤ «Z») : Kills J C A F := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,(Ideal.mul_mono le_rfl hF).trans hr⟩
theorem knock (hA : A ≤ J) (hB : B ≤ J) (hZ : A*«Z» ≤ C ⊔ B*«Z» ⊔ J*F)
    (hF : A^(n+1)*F ≤ C*J^n) (m : ℕ) :
    A^(n+1+m)*«Z» ≤ C*J^(n+m) ⊔ B^m*(A^(n+1)*«Z») := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hv : A^(n+1+m.succ)*«Z» = (A^(n+1+m))*(A*«Z») := by
      rw [show n+1+m.succ=n+1+m+1 by omega,←mul_assoc,←pow_succ]
    rw [hv]
    have hh := Ideal.mul_mono (le_refl (A^(n+1+m))) hZ
    rw [Ideal.mul_sup,Ideal.mul_sup,mul_comm _ C,mul_left_comm _ B,mul_left_comm _ J] at hh
    have h1 : A^(n+1+m) ≤ J^(n+m.succ) := by
      rw [show n+1+m=n+m.succ by omega]
      exact Ideal.pow_right_mono hA _
    refine hh.trans (sup_le (sup_le ((Ideal.mul_mono le_rfl h1).trans le_sup_left)
      ?_) ?_)
    · have h' := Ideal.mul_mono (le_refl B) ih
      rw [Ideal.mul_sup,mul_left_comm B C,←mul_assoc B (B^m),←pow_succ'] at h'
      rw [show n+m.succ=n+m+1 by omega,pow_succ' J]
      exact h'.trans (sup_le_sup (Ideal.mul_mono le_rfl (Ideal.mul_mono hB le_rfl)) le_rfl)
    · rw [pow_add A (n+1) m,mul_comm (A^(n+1)),mul_assoc (A^m)]
      have ht := Ideal.mul_mono (Ideal.pow_right_mono hA m) hF
      rw [mul_left_comm (J^m) C,mul_comm (J^m) (J^n),←pow_add] at ht
      have hu := Ideal.mul_mono (le_refl J) ht
      rw [mul_left_comm J C,←pow_succ'] at hu
      exact hu.trans le_sup_left
theorem Kills.add (hA : A ≤ J) (hB : B ≤ J) (hZ : A*«Z» ≤ C ⊔ B*«Z» ⊔ J*F)
    (hF : Kills J C A F) (hb : Kills J C B «Z») : Kills J C A «Z» := by
  obtain ⟨n,hn⟩ := hF
  obtain ⟨m,hm⟩ := hb
  refine ⟨n+(m+1),?_⟩
  rw [show n+(m+1)+1=n+1+(m+1) by omega]
  refine (knock hA hB hZ hn (m+1)).trans (sup_le le_rfl ?_)
  have hh := Ideal.mul_mono hm (Ideal.pow_right_mono hA (n+1))
  rw [mul_assoc,mul_comm «Z»,mul_assoc C,←pow_add,show m+(n+1)=n+(m+1) by omega] at hh
  exact hh
end Dew71
end
end

/- AtlasDewFoldKills71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset
open scoped Classical Pointwise
variable {R : Type} [CommRing R]
  {A B C D F J «Z» : Ideal R} {q h : ℕ → R} {i j m n : ℕ}
theorem Kills.zero (J C A : Ideal R) : Kills J C A ⊥ :=
  ⟨0,by simp⟩
theorem Kills.bot (J C «Z» : Ideal R) : Kills J C ⊥ «Z» :=
  ⟨0,by simp⟩
theorem Kills.row (hA : A ≤ J) (h : A*«Z» ≤ C ⊔ J*F) (hF : Kills J C A F) :
    Kills J C A «Z» :=
  Kills.add hA (bot_le : (⊥ : Ideal R) ≤ J) (by simpa using h) hF (Kills.bot ..)
theorem Kills.of_linear (hA : A ≤ J) (hB : B ≤ J)
    (h : A*«Z» ≤ C ⊔ B*«Z») (hb : Kills J C B «Z») : Kills J C A «Z» :=
  Kills.add hA hB (by simpa using h) (Kills.zero ..) hb
theorem Kills.fold (hA : A ≤ J) (hB : B ≤ J)
    (h : Kills J (C ⊔ B*«Z») A «Z») (hb : Kills J C B «Z») : Kills J C A «Z» := by
  obtain ⟨r,hr⟩ := h
  have hA' : A^(r+1) ≤ J^(r+1) := Ideal.pow_right_mono hA _
  have hB' : B*J^r ≤ J^(r+1) := by rw [pow_succ'];exact Ideal.mul_mono hB le_rfl
  have hb' : Kills (J^(r+1)) (C*J^r) (B*J^r) «Z» := by
    obtain ⟨n,hn⟩ := hb
    refine ⟨n,?_⟩
    rw [mul_pow,←pow_mul,←pow_mul,mul_right_comm,mul_assoc C,←pow_add]
    have hh := Ideal.mul_mono hn (le_refl (J^(r*(n+1))))
    rw [mul_assoc C,←pow_add,show n+r*(n+1)=r+(r+1)*n by
      simp [mul_add,add_mul,add_comm,add_left_comm]] at hh
    exact hh
  rw [Ideal.sup_mul,mul_right_comm B] at hr
  obtain ⟨n,hn⟩ := Kills.of_linear hA' hB' hr hb'
  rw [←pow_mul,←pow_mul,mul_assoc C,←pow_add] at hn
  refine ⟨r+(r+1)*n,?_⟩
  rw [show r+(r+1)*n+1=(r+1)*(n+1) by rw [mul_add,mul_one];omega]
  exact hn
end Dew71
end
end
