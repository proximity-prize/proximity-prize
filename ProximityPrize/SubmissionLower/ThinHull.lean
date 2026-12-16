import ProximityPrize.SubmissionLower.ThinCount
import Mathlib.Algebra.Polynomial.Inductions

/- Powers of the physical seed, after multiplying by a common denominator,
   and all coefficient polynomials in the translated local parameter. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
namespace Koala6971.Order2.Thin
noncomputable section
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
  {S : Submodule K R} {z f : R}

def spanAt (S : Submodule K R) (z : R) (n : ℕ) (f : R) :=
  ∀ l : ℕ, l ≤ n → z^l*f ∈ S

theorem affine {n : ℕ} (h : spanAt S z (n+1) f) (a b : K) :
    spanAt S z n (((algebraMap K R a)*z + algebraMap K R b)*f) := by
  intro l hl
  have H := S.add_mem (S.smul_mem a (h (l+1) (by omega))) (S.smul_mem b (h l (by omega)))
  simp only [Algebra.smul_def] at H
  convert H using 1
  ring

theorem product {n : ℕ} (h : spanAt S z n f) {y : R}
    (hy : ∃ a b : K, y = algebraMap K R a*z + algebraMap K R b)
    (m : ℕ) (hm : m ≤ n) :
    spanAt S z (n-m) (y^m*f) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    specialize ih (by omega)
    rw [show n-m = n-(m+1)+1 by omega] at ih
    obtain ⟨a,b,hab⟩ := hy
    have p := affine ih a b
    rw [← hab] at p
    rw [pow_succ', mul_assoc]
    exact p

theorem scaled {n : ℕ} (h : spanAt S z n f) {d x : R}
    (hd : ∃ a b : K, d = algebraMap K R a*z + algebraMap K R b)
    (hx : ∃ a b : K, d*x = algebraMap K R a*z + algebraMap K R b)
    {l : ℕ} (hl : l ≤ n) :
    d^n * x^l * f ∈ S := by
  have h₁ := product h hx l hl
  have h₂ := product h₁ hd (n-l) le_rfl 0 (Nat.zero_le _)
  rw [pow_zero,one_mul,mul_pow,mul_assoc (d^l),← mul_assoc,← pow_add,Nat.sub_add_cancel hl,
    ← mul_assoc] at h₂
  exact h₂

open Oct86

theorem Priced.map {V : Submodule K R} {n : ℕ} (hv : Priced V n) (l : R →ₗ[K] R) :
    Priced (V.map l) n := by
  have hi := hv.1
  exact ⟨Module.Finite.map V l, (Submodule.finrank_map_le l V).trans hv.2⟩

variable (K) (t seed valY valP valQ den opp : R) (B J U x : ℕ) (g : K)

def perOpp (o : ℕ) : Submodule K R :=
  let C := min (U-o) x
  (shortSpan K t seed valY valP valQ B J C g).map (LinearMap.mulLeft K (opp^o * den^C))

def hull : Submodule K R :=
  (Finset.range (x+1)).sup (perOpp K t seed valY valP valQ den opp B J U x g)

theorem hull_price (hx : x ≤ U) :
    Priced (hull K t seed valY valP valQ den opp B J U x g)
      (poleRows2 B J * area3 U x x + (x+1)*momentN B J) := by
  have hp (o : ℕ) : Priced (perOpp K t seed valY valP valQ den opp B J U x g o)
      ((min (U-o) x+1)*poleRows2 B J + momentN B J) :=
    (priced K t seed valY valP valQ B J (min (U-o) x) g).map _
  have hc := rows U x x
  rw [min_eq_right hx] at hc
  have hc' := area3_exact U x x
  have eq : (∑ o ∈ Finset.range (x+1), (min (U-o) x+1)) = area3 U x x := by omega
  unfold hull
  refine (Priced.total _ _ (fun o => (min (U-o) x+1)*poleRows2 B J + momentN B J)
    (fun o _ => hp o)).weak ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul,eq,Finset.sum_const,Finset.card_range,
    smul_eq_mul,Nat.mul_comm (area3 U x x)]

theorem hull_mem (u d : R)
    (hd : ∃ a b : K, d = algebraMap K R a*seed + algebraMap K R b)
    (hdu : d*u = seed) (hinv : den*d = 1)
    (ht : t^(B+J) = 0)
    (hy : ∃ y, valY - algebraMap K R g * seed = t*y)
    (hp : ∃ y, t*valP - valY + algebraMap K R g * seed = t^2*y)
    (hc : ∃ y, t^2*valQ - t*valP + valY - algebraMap K R g * seed = t^3*y)
    (v α : K) (i l o a b c : ℕ)
    (ho : o ≤ x) (hl : l ≤ x) (hu : l+o ≤ U) (hb : a+b+c ≤ B) (hj : b+2*c ≤ J) :
    (algebraMap K R v * (u^l*opp^o) * (t+algebraMap K R α)^i) * (valY^a*valP^b*valQ^c)
      ∈ hull K t seed valY valP valQ den opp B J U x g := by
  let C := min (U-o) x
  let V := shortSpan K t seed valY valP valQ B J C g
  let m := valY^a*valP^b*valQ^c
  have hs : spanAt V seed C ((t+algebraMap K R α)^i * m) := by
    intro k hk
    have hpow (n j : ℕ) : t^j * (t+algebraMap K R α)^n * seed^k * m ∈ V := by
      induction n generalizing j with
      | zero =>
        have hm := short_mem K t seed valY valP valQ B J C g ht hy hp hc j k a b c hk hb hj
        unfold jetTerm at hm
        simp only [pow_zero,mul_one]
        unfold m
        convert hm using 1
        ring
      | succ n ih =>
        have hm := V.add_mem (ih (j+1)) (V.smul_mem α (ih j))
        rw [Algebra.smul_def] at hm
        convert hm using 1
        ring
    convert hpow i 0 using 1
    ring
  have ha : ∃ a b : K, d*u = algebraMap K R a*seed + algebraMap K R b :=
    ⟨1,0,by simp [hdu]⟩
  have hs' := V.smul_mem v (scaled hs hd ha (show l ≤ C by unfold C; omega))
  unfold hull
  apply Finset.le_sup (f:=perOpp K t seed valY valP valQ den opp B J U x g)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le ho))
  refine Submodule.mem_map.mpr ⟨_, hs', ?_⟩
  rw [LinearMap.mulLeft_apply,Algebra.smul_def]
  change opp^o * den^C * (algebraMap K R v * (d^C * u^l * ((t+algebraMap K R α)^i * m))) = _
  calc
    _ = (den*d)^C * ((algebraMap K R v * (u^l*opp^o) * (t+algebraMap K R α)^i)*m) := by
      rw [mul_pow];ring
    _ = _ := by rw [hinv,one_pow,one_mul]

end
end Koala6971.Order2.Thin
