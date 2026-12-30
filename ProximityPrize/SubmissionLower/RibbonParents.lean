import ProximityPrize.SubmissionLower.RevisedBases
import ProximityPrize.SubmissionLower.Sky094
import ProximityPrize.SubmissionLower.RevisedSky083
import ProximityPrize.SubmissionLower.RevisedCatalog
import ProximityPrize.SubmissionLower.Frost092
import ProximityPrize.SubmissionLower.RevisedNorth053
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
/- AtlasPowerGrowth71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "R" => MvPolynomial σ K
variable {A B : Submodule K (MvPolynomial σ K)} {φ : MvPolynomial σ K →ₐ[K] L}
variable {P : Ideal (MvPolynomial σ K)} {n : ℕ}
theorem lead_monomial (n a : ℕ) :
    Coeff (fun i : ℕ => (↑(a*i^n) : ℤ)) n ((n.factorial:ℤ)*a) := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    have h := coeff_affine ih 1 0
    convert h using 1
    · ext m; simp [pow_succ]; ring
    · simp [Nat.factorial_succ];ring
theorem growth_from_coeff {f : ℕ → ℕ} {r : ℤ}
    (hc : Coeff (fun i => ↑(f i)) n r) (hr : 0 < r) : Growth f n := by
  constructor
  · let a := r.toNat+1
    have ha : r < (n.factorial:ℤ)*a := by
      have hp : (1:ℤ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
      have hl : r < (a:ℤ) := by unfold a;omega
      exact hl.trans_le (le_mul_of_one_le_left (by positivity) hp)
    obtain ⟨k,hk⟩ := coeff_plus (lead_monomial n a) (scale_coeff hc (-1))
    obtain ⟨p,hp⟩ := eventually_positive (d:=n)
      (f:=fun i => (↑(a*i^n):ℤ)+(-1)*(f i:ℤ))
      (show ∃ k, ∀ i ≥ k, _ from ⟨k,fun i hi => by rw [hk i hi];omega⟩)
    exact ⟨p,a,fun i hi => by have := hp i hi;omega⟩
  · rintro j rfl ⟨m,b,hb⟩
    have hl := hc.compare (coeff_up (lead_monomial j b) (Nat.lt_succ_self j))
      ⟨m,fun i hi => by exact_mod_cast hb i hi⟩
    omega
end Atlas71.Multi
end
end

/- AtlasPrimeGrowth71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "R" => MvPolynomial σ K
variable {A B : Submodule K (MvPolynomial σ K)} {φ : MvPolynomial σ K →ₐ[K] L}
variable {P : Ideal (MvPolynomial σ K)} {n : ℕ}
theorem Ratios.cover (h : Ratios φ)
    {A : Submodule K L}
    (hA : (1:L) ∈ A) (vars : ∀ i, φ («X» i) ∈ A) : Cover A := by
  have hp (f : MvPolynomial σ K) : ∃ m : ℕ, φ f ∈ A^m := by
    induction f using MvPolynomial.induction_on with
    | C a =>
      refine ⟨0,?_⟩
      rw [show C a = algebraMap K (MvPolynomial σ K) a from rfl, φ.commutes]
      simp
    | add p q h1 h2 =>
      obtain ⟨m,hm⟩ := h1
      obtain ⟨n,hn⟩ := h2
      refine ⟨max m n,?_⟩
      rw [map_add]
      exact Submodule.add_mem _ (pow_inc hA (le_max_left _ _) hm) (pow_inc hA (le_max_right _ _) hn)
    | mul_X p i h1 =>
      obtain ⟨m,hm⟩ := h1
      refine ⟨m+1,?_⟩
      rw [map_mul,pow_succ]
      exact Submodule.mul_mem_mul hm (vars i)
  apply cover_from_ratios
  intro x
  obtain ⟨p,q,hq,rfl⟩ := h x
  obtain ⟨m,hm⟩ := hp p
  obtain ⟨n,hn⟩ := hp q
  refine ⟨max m n,φ q,hq,pow_inc hA (le_max_right _ _) hn,?_⟩
  rw [mul_div_cancel₀ _ hq]
  exact pow_inc hA (le_max_left _ _) hm
theorem rank_table (φ : R →ₐ[K] L) (A B : Submodule K R)
    [Module.Finite K A] [Module.Finite K B] :
    H (A.map φ.toLinearMap) (B.map φ.toLinearMap) = ranks A B (RingHom.ker φ) := by
  funext i j
  have he : Atlas71.cell (A.map φ.toLinearMap) (B.map φ.toLinearMap) (i,j) =
      (cell A B i j).map φ.toLinearMap := by
    change (A.map φ.toLinearMap)^i * (B.map φ.toLinearMap)^j = _
    rw [← scaled_plain,← scaled_plain φ B,scaled_pow,scaled_pow,scaled_prod,
        one_pow,one_pow,one_mul,scaled_plain,cell]
  rw [H,Hilb,he,ranks,col_ker]
theorem rank_col (φ : R →ₐ[K] L) (A : Submodule K R)
    (h : Good A) (i : ℕ) :
    col (RingHom.ker φ) (A^i) = term (A.map φ.toLinearMap) i := by
  have := (h.pow i).2
  rw [col_ker,term,Rk,← scaled_plain φ A,scaled_pow,one_pow,scaled_plain]
theorem prime_growth [Finite σ] [Infinite K] (φ : R →ₐ[K] L) (h : Good A) (ha : Ample A) :
    Growth (Rk (A.map φ.toLinearMap)) (dim (RingHom.ker φ)) := by
  have := h.2
  have h' := pure_symbol (RingHom.ker φ) h ha le_rfl
  simp_rw [rank_col φ A h] at h'
  apply growth_from_coeff h'
  have hp := deg_positive (RingHom.ker_isPrime φ).ne_top h ha
  rw [deg,mixed] at hp
  exact_mod_cast hp
end Atlas71.Multi
end
end

/- AtlasPrimeIndex71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "R" => MvPolynomial σ K
variable {A B : Submodule K (MvPolynomial σ K)} {φ : MvPolynomial σ K →ₐ[K] L}
variable {P : Ideal (MvPolynomial σ K)} {n : ℕ}
variable [Fintype σ] [Infinite K]
theorem geom_pair_degree (hm : Ratios φ) (ha : Ample A) (hA : Good A)
    (hB : Good B) (hx : ∀ i, MvPolynomial.X i ∈ A) (hy : ∀ i, MvPolynomial.X i ∈ B)
    {u v : ℕ} (hg : Growth (Rk (A.map φ.toLinearMap)) (u+v))
    (hd : dim (RingHom.ker φ) ≤ u+v) :
    ∃ r : ℕ, Degree (H (A.map φ.toLinearMap) (B.map φ.toLinearMap)) u v r ∧
      mixed (RingHom.ker φ) (List.replicate v B ++ List.replicate u A) = r := by
  have h₁ : (1:L) ∈ A.map φ.toLinearMap := ⟨1,hA.1,map_one φ⟩
  have h₂ : (1:L) ∈ B.map φ.toLinearMap := ⟨1,hB.1,map_one φ⟩
  have := hA.2
  have := hB.2
  obtain ⟨r,_,hr⟩ := degree_exists h₁ h₂
    (hm.cover h₁ (fun i => Submodule.mem_map_of_mem (hx i)))
    (hm.cover h₂ (fun i => Submodule.mem_map_of_mem (hy i))) u v hg
  refine ⟨r,hr,?_⟩
  obtain ⟨k,hk⟩ := symbol_pair ha hA hB hd
  obtain ⟨t,ht⟩ := hr
  have he := rank_table φ A B
  rw [he] at ht
  have h := (hk (t+k) (t+k) (by omega) (by omega)).symm.trans
    (ht _ _ (by omega) (fun _ => by omega) (fun _ => by omega))
  rw [mixed,h,Int.cast_natCast]
theorem geom_index_gen (hm : Ratios φ) (hA : Good A) (hB : Good B)
    (hx : ∀ i, MvPolynomial.X i ∈ A) (hy : ∀ i, MvPolynomial.X i ∈ B)
    (hg : Growth (Rk (A.map φ.toLinearMap)) (n+2))
    (hd : dim (RingHom.ker φ) ≤ n+2) :
    mixed (RingHom.ker φ) (List.replicate (n+2) A) *
      mixed (RingHom.ker φ) (B::B::List.replicate n A) ≤
      mixed (RingHom.ker φ) (B::List.replicate (n+1) A) ^ 2 := by
  have h₁ : (1:L) ∈ A.map φ.toLinearMap := ⟨1,hA.1,map_one φ⟩
  have h₂ : (1:L) ∈ B.map φ.toLinearMap := ⟨1,hB.1,map_one φ⟩
  have := hA.2
  have := hB.2
  have hf (u v : ℕ) := geom_pair_degree hm (ample_coords hA.1 hx) hA hB hx hy (u:=u) (v:=v)
  obtain ⟨r,hr,pr⟩ := hf (u:=n+2) (v:=0) hg hd
  obtain ⟨s,hs,ps⟩ := hf (u:=n+1) (v:=1) hg hd
  obtain ⟨t,ht,pt⟩ := hf (u:=n) (v:=2) hg hd
  have he := mixed_index h₁ h₂
    (hm.cover h₁ (fun i => Submodule.mem_map_of_mem (hx i)))
    (hm.cover h₂ (fun i => Submodule.mem_map_of_mem (hy i))) n 0 hg hr hs ht
  simp only [List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append] at pr ps pt ⊢
  rw [pr,pt,ps]
  exact_mod_cast he
theorem geom_index_any (hm : Ratios φ) (hA : Good A) (hB : Good B)
    (hx : ∀ i, MvPolynomial.X i ∈ A) (hg : Growth (Rk (A.map φ.toLinearMap)) (n+2))
    (hd : dim (RingHom.ker φ) ≤ n+2) :
    mixed (RingHom.ker φ) (List.replicate (n+2) A) *
      mixed (RingHom.ker φ) (B::B::List.replicate n A) ≤
      mixed (RingHom.ker φ) (B::List.replicate (n+1) A) ^ 2 := by
  have hy : ∀ i, MvPolynomial.X i ∈ A*B := fun i => le_prod hB.1 (hx i)
  have h := geom_index_gen hm hA (hA.mul hB) hx hy hg hd
  have hl := ProperList.replicate hA n
  have hs : dim (RingHom.ker φ) ≤ (A::List.replicate n A).length+1 := by simpa using hd
  have hb : dim (RingHom.ker φ) ≤ (B::List.replicate n A).length+1 := by simpa using hd
  have ht : dim (RingHom.ker φ) ≤ (A*B::List.replicate n A).length+1 := by simpa using hd
  simp only [List.replicate_succ] at h ⊢
  rw [mixed_mul (hl.cons (hA.mul hB)) ht hA hB,
    mixed_perm ((hl.cons (hA.mul hB)).cons hA) (by simpa using hd) (List.Perm.swap _ _ _),
    mixed_perm ((hl.cons (hA.mul hB)).cons hB) (by simpa using hd) (List.Perm.swap _ _ _),
    mixed_mul (hl.cons hA) hs hA hB,mixed_mul (hl.cons hB) hb hA hB,
    mixed_perm ((hl.cons hB).cons hA) (by simpa using hd) (List.Perm.swap _ _ _)] at h
  linarith only [h]
theorem prime_index (hp : P.IsPrime) (hA : Good A) (hB : Good B)
    (hx : ∀ i, MvPolynomial.X i ∈ A) (hd : dim P = n+2) :
    mixed P (List.replicate (n+2) A) *
      mixed P (B::B::List.replicate n A) ≤
      mixed P (B::List.replicate (n+1) A) ^ 2 := by
  have hu := prime_growth (geomPoint P) hA (ample_coords hA.1 hx)
  have h := geom_index_any (geom_ratios P) hA hB hx (n:=n)
  rw [ker_geomPoint,hd] at hu
  rw [ker_geomPoint] at h
  exact h hu hd.le
end Atlas71.Multi
end
end

namespace Iris71.Motion
set_option maxHeartbeats 2000000

theorem dominant_square (a b c : ℚ)
    (h : ∀ n : ℕ, (n:ℚ)^2*a ≤ ((n:ℚ)*b+c)^2) : a ≤ b^2 := by
  by_contra! hn
  have hp := sub_pos.mpr hn
  obtain ⟨n,hn⟩ := exists_nat_gt (max 1 ((2*b*c+c^2)/(a-b^2)))
  have ha : 1 < (n:ℚ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hb := (div_lt_iff₀ hp).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  have hc := mul_lt_mul_of_pos_left hb (show 0 < (n:ℚ) by linarith)
  linarith only [h n,hc,mul_nonneg (sub_nonneg.mpr ha.le) (sq_nonneg c)]

theorem surface_reverse {w x t v u : ℚ}
    (hw : 0 ≤ w) (hu : 0 < u) (hwy : w ≤ v) (hvx : 2*v ≤ x)
    (hi : w*(u^2*x + 2*u*v*t) ≤ (u*v+v*u)^2) :
    w*(t+u) ≤ x*u := by
  rcases hw.eq_or_lt with he|he
  · rw [← he,zero_mul]
    exact mul_nonneg (by linarith only [hw,hwy,hvx]) hu.le
  have hv := he.trans_le hwy
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos (by norm_num : (0:ℚ) < 2) hu) hv)
  linarith only [hi,mul_le_mul_of_nonneg_left hvx (mul_nonneg hw (sq_nonneg u)),
    mul_le_mul_of_nonneg_left hvx (mul_nonneg (mul_nonneg (by norm_num : (0:ℚ) ≤ 2)
      (sq_nonneg u)) hv.le)]

end Iris71.Motion

section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 23000
noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K : Type} [Field K] [Fintype σ] [Infinite K]
variable {A B C : Submodule K (MvPolynomial σ K)} {P : Ideal (MvPolynomial σ K)}
private theorem ix_single (h : Good A) : ProperList [A] := by simpa [ProperList] using h
private theorem ix_swap (hh : dim P = 2) (ha : Good A) (hb : Good B) :
    mixed P [A,B] = mixed P [B,A] :=
  mixed_perm ((ix_single hb).cons ha) hh.le (List.Perm.swap _ _ [])
private theorem ix_nat (hh : dim P = 2) (ha : Good A) (hb : Good B) :
    ∃ n : ℕ, mixed P [A,B] = n := by
  have h := symbol_lower (I:=P) ((ix_single hb).cons ha) hh.le
  refine ⟨(symbol P [A,B]).toNat,?_⟩
  unfold mixed
  rw [← Int.cast_natCast,Int.toNat_of_nonneg h]

theorem motion_index (hp : P.IsPrime) (hh : dim P = 2) (ha : Good A) (hb : Good B) :
    mixed P [A,A]*mixed P [B,B] ≤ mixed P [A,B]^2 := by
  let L := standard σ K
  have hl : Good L := standard_good _ _
  apply Iris71.Motion.dominant_square _ _ (mixed P [L,B])
  intro n
  have hn := ha.pow n
  have hq := hn.mul hl
  have hsub : A^n ≤ A^n * L := le_prod hl.1
  have hx : ∀ i, MvPolynomial.X i ∈ A^n * L := by
    rw [mul_comm]
    exact fun i => le_prod hn.1 (show MvPolynomial.X i ∈ L from
      by simp [L,standard,mem_restrictTotalDegree])
  have hh₁ := prime_index hp hq hb hx (n:=0) hh
  change mixed P [A^n*L,A^n*L]*mixed P [B,B] ≤ mixed P [B,A^n*L]^2 at hh₁
  rw [ix_swap hh hb hq,mixed_mul (ix_single hb) hh.le hn hl,
    mixed_pow (ix_single hb) hh.le ha] at hh₁
  have hle : (n:ℚ)^2*mixed P [A,A] ≤ mixed P [A^n*L,A^n*L] := by
    have hs := mixed_mono (ix_single hn) hh.le hn hq hsub
    rw [ix_swap hh hq hn] at hs
    have ht := hs.trans (mixed_mono (ix_single hq) hh.le hn hq hsub)
    rw [mixed_pow (ix_single hn) hh.le ha,ix_swap hh ha hn,
      mixed_pow (ix_single ha) hh.le ha] at ht
    linarith only [ht]
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hle
    (mixed_nonneg ((ix_single hb).cons hb) hh.le)).trans hh₁

theorem motion_reverse_pair (hp : P.IsPrime) (hh : dim P = 2)
    (ha : Good A) (hb : Good B) (hc : Good C)
    (hu : 0 < mixed P [A,C])
    (h₁ : mixed P [A,A] ≤ mixed P [A,B])
    (h₂ : 2*mixed P [A,B] ≤ mixed P [B,B]) :
    mixed P [A,A]*(mixed P [B,C]+mixed P [A,C]) ≤ mixed P [B,B]*mixed P [A,C] := by
  obtain ⟨u,he⟩ := ix_nat hh ha hc
  obtain ⟨v,hf⟩ := ix_nat hh ha hb
  let D := B^u*C^v
  have hbu := hb.pow u
  have hcv := hc.pow v
  have hd : Good D := hbu.mul hcv
  have hw := mixed_nonneg ((ix_single ha).cons ha) hh.le
  have ht := mixed_nonneg ((ix_single hc).cons hc) hh.le (I:=P)
  have h₃ := motion_index hp hh ha hd
  have hsum {E : Submodule K (MvPolynomial σ K)} (h : Good E) :
      mixed P [E,D] = (u:ℚ)*mixed P [B,E]+v*mixed P [C,E] := by
    rw [ix_swap hh h hd]
    unfold D
    rw [mixed_mul (ix_single h) hh.le hbu hcv,mixed_pow (ix_single h) hh.le hb,
      mixed_pow (ix_single h) hh.le hc]
  rw [hsum hd,hsum hb,hsum hc,hsum ha,ix_swap hh hc hb,
    ix_swap hh hb ha,ix_swap hh hc ha,← he,← hf] at h₃
  apply Iris71.Motion.surface_reverse hw hu h₁ h₂
  linarith only [h₃,mul_nonneg (mul_nonneg hw (sq_nonneg (mixed P [A,B]))) ht]
end Atlas71.Multi
end
end

/- IrisGeoDirectPlane -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
variable {Z₀ : Ideal R} {F : R} {d : ℕ} {k u l w : ℚ}
local notation "U" => axisU
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem row_plane_low (q : PlaneLaw Z₀ F d) (hp : Z₀.IsPrime) (hd : dim Z₀ = 3)
    (hi : seedIdeal Z₀ = ⊥) (hv : dim (planeIdeal Z₀) = 3) (hx : 1 ≤ planeX F)
    (hy : planeY F = 1) (hu : 0 ≤ u) (hl : 0 ≤ l) :
    row (planeX F) (planeY F) (planeHeight F) k u l w (graphArea Z₀) ≤
      u*(indexX Z₀+graphArea Z₀ B₁ B₁)+l*(indexS Z₀+planeX F*indexX Z₀)+
      reciprocal k*extra (planeX F) (planeY F) (depthM Z₀) (depthN Z₀) w := by
  have hs := seed_first hi
  have hw := graph_width hp hd hv
  rw [graph_height q] at hw
  have hₓ : (1:ℚ) ≤ planeX F := by exact_mod_cast hx
  have hU : graphArea Z₀ U S = (d:ℚ)*planeY F := (graph_seed hp hd hs axisU_good).trans q.value
  have hL : graphArea Z₀ B₁ S = (d:ℚ)*planeX F := (graph_seed hp hd hs (frame_good ..)).trans q.total
  have hM : graphArea Z₀ B₂ S = 2*depthM Z₀ := by
    rw [graph_seed hp hd hs (frame_good ..),depthM];ring
  have hv' : graphArea Z₀ B₂ U = indexX Z₀ := rfl
  rw [row,hU,hL,hM,hv',graph_height q]
  apply add_le_add
  · apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ hu
      rw [hy,Nat.cast_one]
      exact le_of_eq (by ring)
    apply mul_le_mul_of_nonneg_left _ hl
    linarith only [graph_pair hd,mul_le_mul_of_nonneg_left hw
      (show 0 ≤ (planeX F:ℚ)-1/2 by linarith only [hₓ])]
  rw [extra,depth_value q]
  exact le_of_eq (by ring)
end Iris71.Geo.Flow
end
end

/- IrisHollowSlots -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Hollow
open Koala73.Geometry MvPolynomial Finset Flow Ruling Atlas71 Atlas71.Multi Atlas71.Last Iris71.Certificate.Corridor.Section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "v" => MvPolynomial.X
variable {P : Ideal R} {n m k : ℕ} {axis : Bool}
abbrev view (e : Fin n → Fin 5) (P : Ideal R) :=
  P.comap (rename e : MvPolynomial (Fin n) Ω →ₐ[Ω] R)
theorem nested (P : Ideal R) (e : Fin m → Fin 5) (f : Fin n → Fin m) :
    (view e P).comap (rename f : MvPolynomial (Fin n) Ω →ₐ[Ω] _) = view (e ∘ f) P := by
  ext g
  simp only [view,Ideal.mem_comap,rename_rename]
theorem lower (hp : P.IsPrime) (e : Fin n → Fin 5) (f : Fin m → Fin 5)
    (h : ∀ i, ∃ j, f j = e i) : dim (view e P) ≤ dim (view f P) := by
  choose k hk using h
  have he : f ∘ k = e := funext hk
  have hq : (view f P).IsPrime := hp.comap _
  have hd := dim_pullback (rename k) hq
  rw [nested,he] at hd
  exact hd
theorem equal (hp : P.IsPrime) (e : Fin n → Fin 5) (f : Fin m → Fin 5)
    (h : ∀ i, ∃ j, f j = e i) (h' : ∀ i, ∃ j, e j = f i) :
    dim (view e P) = dim (view f P) :=
  (lower hp e f h).antisymm (lower hp f e h')
def reorder : Fin 5 → Fin 5 := ![0,3,4,1,2]
def swapJets : Fin 5 → Fin 5 := ![0,2,1,3,4]
def three : Fin 3 → Fin 5 := ![0,3,4]
abbrev swapped (P : Ideal R) := view swapJets P
abbrev sorted (P : Ideal R) := view reorder P
theorem full_dim (hp : P.IsPrime) (e : Fin 5 → Fin 5) (he : Function.Surjective e) :
    dim (view e P) = dim P := by
  have h := equal hp e id (fun i => ⟨e i,rfl⟩) he
  have h₀ : view id P = P := by ext x;simp [view]
  rwa [h₀] at h
theorem sorted_dim (hp : P.IsPrime) : dim (sorted P) = dim P :=
  full_dim hp _ (fun i => ⟨(![0,3,4,1,2] : Fin 5 → Fin 5) i,by fin_cases i <;> rfl⟩)
theorem swapped_dim (hp : P.IsPrime) : dim (swapped P) = dim P :=
  full_dim hp _ (fun i => ⟨swapJets i,by fin_cases i <;> rfl⟩)
theorem seed_lower (h : Parent P axis) (e : Fin n → Fin 5)
    (he : ∀ i, ∃ j, e j = seedSlot slots i) : 2 ≤ dim (view e P) := by
  have hh := lower h.prime (seedSlot slots) e he
  change dim (seedIdeal P) ≤ _ at hh
  rwa [h.seeds,dim_zero_ideal,Fintype.card_fin] at hh
theorem plane_lower (h : Parent P axis) : 2 ≤ dim (planeIdeal P) := by
  apply seed_lower h planeVar
  intro i;fin_cases i
  · exact ⟨2,rfl⟩
  exact ⟨3,rfl⟩
theorem three_dim (h : Parent P axis) (hv : dim (planeIdeal P) = 2) :
    dim (view three P) = 2 := by
  apply le_antisymm
  · rw [← hv]
    exact lower h.prime three planeVar (fun i => ⟨(![0,2,3] : Fin 3 → Fin 4) i,
      by fin_cases i <;> rfl⟩)
  exact seed_lower h three (fun i => ⟨i.succ,by fin_cases i <;> rfl⟩)
end Iris71.Geo.Hollow
end
end

/- IrisHollowPlane -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Hollow
open Koala73.Geometry MvPolynomial Finset Flow Ruling Atlas71 Atlas71.Multi Atlas71.Last Iris71.Certificate.Corridor.Section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "v" => MvPolynomial.X
variable {P : Ideal R} {axis : Bool} {F : R} {d : ℕ}
theorem sorted_jets (P : Ideal R) : jetIdeal (sorted P) = view three P := by
  have he : reorder ∘ xSlot slots = three := by funext i;fin_cases i <;> rfl
  rw [←he]
  exact nested ..
theorem reordered_three (hp : P.IsPrime) :
    dim (removeOne 3 (sorted P)) = dim (planeIdeal P) := by
  unfold removeOne sorted projectVar
  rw [nested]
  exact equal hp (reorder ∘ retainVar 3) planeVar
    (fun i => ⟨(![0,2,3,1] : Fin 4 → Fin 4) i,by fin_cases i <;> rfl⟩)
    (fun i => ⟨(![0,3,1,2] : Fin 4 → Fin 4) i,by fin_cases i <;> rfl⟩)
theorem reordered_four (hp : P.IsPrime) :
    dim (removeOne 4 (sorted P)) = dim (planeIdeal (swapped P)) := by
  unfold removeOne sorted projectVar planeIdeal swapped
  rw [nested,nested]
  exact equal hp (reorder ∘ retainVar 4) (swapJets ∘ planeVar)
    (fun i => ⟨(![0,2,3,1] : Fin 4 → Fin 4) i,by fin_cases i <;> rfl⟩)
    (fun i => ⟨(![0,3,1,2] : Fin 4 → Fin 4) i,by fin_cases i <;> rfl⟩)
theorem replane (h : Parent P axis) (hv : dim (planeIdeal P) = 2) :
    dim (planeIdeal (swapped P)) = 3 := by
  have hs : (sorted P).IsPrime := h.prime.comap _
  have hd : dim (removeOne 3 (sorted P)) < dim (sorted P) := by
    rw [reordered_three h.prime,hv,sorted_dim h.prime,h.size]
    decide
  rw [←reordered_four h.prime,extra_t hs hd,sorted_jets,cylinder_dim
    (I:=view three P) (h.prime.comap _),three_dim h hv]
theorem three_inj : Function.Injective three := by
  intro i j;fin_cases i <;> fin_cases j <;> decide
theorem no_slope (h : Parent P axis) (hv : dim (planeIdeal P) = 2)
    (q : PlaneLaw (swapped P) F d) : planeY F = 0 := by
  obtain ⟨p,hp,he⟩ := prime_view h.prime three_inj
    (show dim (view three P)+1 = Fintype.card (Fin 3) by rw [three_dim h hv,Fintype.card_fin])
  have hm : rename three p ∈ P := by
    change p ∈ view three P
    rw [view,he]
    exact Ideal.mem_span_singleton_self _
  have hu : swapJets ∘ three = three := by funext i;fin_cases i <;> rfl
  have hs : rename three p ∈ swapped P := by
    rw [swapped,view,Ideal.mem_comap,rename_rename,hu]
    exact hm
  have hz (i : Fin 5) (hi : i = 1 ∨ i = 2) : degreeOf i (rename three p) = 0 := by
    by_contra hh
    obtain ⟨j,_,hj⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hh)
    subst i
    fin_cases j <;> revert hi <;> decide
  exact Nat.eq_zero_of_le_zero ((var_dvd 1 ((q.test _ (hz 2 (.inr rfl))).mp hs)
    hp.ne_zero).trans (hz 1 (.inl rfl)).le)
theorem stable (hw : degreeOf 2 F = 0) (hy : planeY F = 0) :
    rename swapJets F = F := by
  obtain ⟨p,hp⟩ := exists_rename_eq_of_vars_subset_range F three three_inj (by
    intro i hi
    have hn := mem_vars_iff_degreeOf_ne_zero.mp hi
    fin_cases i
    · exact ⟨0,rfl⟩
    · exact (hn hy).elim
    · exact (hn hw).elim
    · exact ⟨1,rfl⟩
    exact ⟨2,rfl⟩)
  have hu : swapJets ∘ three = three := by funext i;fin_cases i <;> rfl
  rw [←hp,rename_rename,hu]
theorem scalar_mem (q : PlaneLaw (swapped P) F d) (hy : planeY F = 0) : F ∈ P := by
  have hh := q.mem
  rwa [swapped,view,Ideal.mem_comap,stable q.free hy] at hh
theorem swapped_law (h : Parent P axis) (hv : dim (planeIdeal P) = 2) :
    ∃ F d, PlaneLaw (swapped P) F d ∧ planeY F = 0 ∧ F ∈ P := by
  obtain ⟨F,d,q⟩ := plane_law (P:=swapped P) (h.prime.comap _)
    ((swapped_dim h.prime).trans h.size) (replane h hv)
  exact ⟨F,d,q,no_slope h hv q,scalar_mem q (no_slope h hv q)⟩
end Iris71.Geo.Hollow
end
end

/- IrisHollowWidth -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Hollow
open Koala73.Geometry MvPolynomial Finset Flow Ruling Atlas71 Atlas71.Multi Atlas71.Last Iris71.Certificate.Corridor.Section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "v" => MvPolynomial.X
variable {P : Ideal R} {axis : Bool} {F : R} {d : ℕ}
variable {l : List System}
open Iris71.Height
abbrev flipMap : R →ₐ[Ω] R := rename swapJets
theorem swap_inj : Function.Injective swapJets := by
  intro i j;fin_cases i <;> fin_cases j <;> decide
theorem carry_axis (i : Fin 5) (hi : swapJets i = i) :
    carry flipMap (varied Ω (v i : R)) = varied Ω (v i : R) := by
  simp [carry,flipMap,varied,Submodule.map_span,hi]
theorem carry_u : carry flipMap axisU = axisU := carry_axis _ rfl
theorem carry_s : carry flipMap S = S := by rw [S_varied,carry_axis _ rfl]
theorem carry_t : carry flipMap T = T := by rw [T_varied,carry_axis _ rfl]
theorem carry_frame : carry flipMap (frame 1 1) ≤ frame 1 2 := by
  rintro _ ⟨f,hf,rfl⟩
  change rename swapJets f ∈ frame 1 2
  rw [frame,boxSpace,mem_restrictSupport_iff]
  intro m hm
  rw [Finset.mem_coe,support_rename_of_injective swap_inj] at hm
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hm
  change f ∈ frame 1 1 at hf
  rw [frame,boxSpace,mem_restrictSupport_iff] at hf
  have h₁ : a 0+a 1+a 2 ≤ 1 := (hf ha).1
  have h₂ : a 3 ≤ 0 := (hf ha).2.2 0
  have h₃ : a 4 ≤ 0 := (hf ha).2.2 1
  have he (i : Fin 5) : Finsupp.mapDomain swapJets a (swapJets i) = a i :=
    Finsupp.mapDomain_apply_of_injective swap_inj _ _
  let b := Finsupp.mapDomain swapJets a
  change b (swapJets 0)+b (swapJets 2)+b (swapJets 1) ≤ 1 ∧
    b (swapJets 2)+2*b (swapJets 1) ≤ 2 ∧ ∀ j : Fin 2, b (seedSlot slots j) ≤ _
  unfold b
  simp only [he]
  refine ⟨by omega,by omega,?_⟩
  intro j
  fin_cases j
  · exact (he 3).trans_le h₂
  exact (he 4).trans_le h₃
theorem projected (hp : P.IsPrime) (hd : dim P = 3) (hl : ProperList l) (hn : l.length = 3) :
    mixed (swapped P) l ≤ mixed P (l.map (carry flipMap)) := by
  have he : dim P = dim (P.comap flipMap) := (swapped_dim hp).symm
  have h₀ : dim (P.comap flipMap) ≤ l.length := by rw [←he,hd,hn]
  obtain ⟨e,h₁,h₂⟩ := projection_degree hp flipMap he
  rw [h₂ l hl h₀]
  exact le_mul_of_one_le_left (mixed_nonneg hl h₀) (by exact_mod_cast h₁)
theorem front_scale_gen (hd : dim P = 3) (hl : ProperList l) (hn : l.length = 2)
    (k : ℕ) (h₀ : k ≤ 14448) :
    k*mixed P (carry flipMap (frame 1 1)::l) ≤ mixed P («Y»::l) := by
  have hd' : dim P ≤ l.length+1 := by rw [hd,hn]
  have h₁ := mixed_mono hl hd' (carry_good _ (frame_good 1 1)) (frame_good 1 2) carry_frame
  have hy : Good «Y» := frame_good 88024 28896
  have h₂ := frame_power (n:=k) (d:=1) (w:=2) (m:=1) (by omega) (by omega)
  have h₃ := mixed_mono hl hd' ((frame_good 1 2).pow k) (hy.pow 1) h₂
  rw [mixed_pow hl hd' (frame_good 1 2),pow_one] at h₃
  exact (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k)).trans h₃
theorem front_scale (hd : dim P = 3) (hl : ProperList l) (hn : l.length = 2) :
    14448*mixed P (carry flipMap (frame 1 1)::l) ≤ mixed P («Y»::l) := by
  simpa only [Nat.cast_ofNat] using front_scale_gen hd hl hn 14448 le_rfl
theorem base_scale_gen (hd : dim P = 3) (hl : ProperList l) (hn : l.length = 2)
    (k : ℕ) (hk : k ≤ 88024) :
    k*mixed P (axisU::l) ≤ mixed P («Y»::l) := by
  have hd' : dim P ≤ l.length+1 := by rw [hd,hn]
  have hy : Good «Y» := frame_good 88024 28896
  have h₂ := (axisU_cap k).trans
    (frame_power (n:=k) (d:=1) (w:=0) (m:=1) (by omega) (by omega))
  have h₃ := mixed_mono hl hd' (axisU_good.pow k) (hy.pow 1) h₂
  rw [mixed_pow hl hd' axisU_good,pow_one] at h₃
  exact h₃
theorem base_scale (hd : dim P = 3) (hl : ProperList l) (hn : l.length = 2) :
    88024*mixed P (axisU::l) ≤ mixed P («Y»::l) := by
  simpa only [Nat.cast_ofNat] using base_scale_gen hd hl hn 88024 le_rfl
end Iris71.Geo.Hollow
end
end

/- IrisHollowDegrees -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Hollow
open Koala73.Geometry MvPolynomial Finset Flow Ruling Atlas71 Atlas71.Multi Atlas71.Last Iris71.Certificate.Corridor.Section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "v" => MvPolynomial.X
variable {P : Ideal R} {axis : Bool} {F : R} {d : ℕ}
open Iris71.Height
open Iris71.Dual (θ)
theorem scalar_degree (h : Parent P axis) (q : PlaneLaw (swapped P) F d) :
    (θ/2)*(planeX F:ℚ) ≤ degreeG P := by
  have hl : ProperList [S,T] := (proper1 T_good).cons S_good
  have hu := projected h.prime h.size (hl.cons (frame_good 1 1)) rfl
  simp only [List.map_cons,List.map_nil,carry_s,carry_t,q.total] at hu
  have hd := front_scale h.size hl rfl
  have he : (planeX F:ℚ) ≤ d*(planeX F:ℚ) :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast q.pos)
  unfold θ degreeG
  linarith only [he,hu,hd]
theorem scalar_side (h : Parent P axis) {L : System} (hl : Good L) (hc : carry flipMap L = L)
    (hw : mixed (swapped P) [axisU,frame 1 1,L] = mixed (swapped P) [frame 1 1,frame 1 1,L]) :
    θ/2*mixed (swapped P) [frame 1 1,frame 1 1,L] ≤ mixed P [«Y»,«Y»,L]/88024^2 := by
  have hv := frame_good 1 1
  have hy : Good «Y» := frame_good ..
  have hp := proper1 hl
  have h₀ := projected h.prime h.size ((hp.cons hv).cons axisU_good) rfl
  simp only [List.map_cons,List.map_nil,carry_u,hc,hw] at h₀
  have h₁ := base_scale h.size (hp.cons (carry_good flipMap hv)) rfl
  rw [three_swap h.size hy (carry_good flipMap hv) hl] at h₁
  have h₂ := front_scale h.size (hp.cons hy) rfl
  unfold θ
  linarith only [h₀,h₁,h₂]
theorem scalar_heights (h : Parent P axis) (hv : dim (planeIdeal P) = 2)
    (q : PlaneLaw (swapped P) F d) :
    (θ/2)*(planeB F:ℚ) ≤ degreeI P ∧ (θ/2)*(planeA F:ℚ) ≤ degreeJ P := by
  obtain ⟨h₁,h₂⟩ := plane_widths (P:=swapped P) (h.prime.comap _)
    ((swapped_dim h.prime).trans h.size) (replane h hv)
  have hi := scalar_side h S_good carry_s h₁
  have hj := scalar_side h T_good carry_t h₂
  rw [q.first] at hi
  rw [q.second] at hj
  have hm (n : ℕ) : (θ/2)*(n:ℚ) ≤ (θ/2)*(d*(n:ℚ)) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (by exact_mod_cast q.pos)) (by norm_num [θ])
  exact ⟨(hm _).trans hi,(hm _).trans hj⟩
end Iris71.Geo.Hollow
end
end

/- IrisHollowStatic -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Hollow
open Koala73.Geometry MvPolynomial Finset Flow Ruling Atlas71 Atlas71.Multi Atlas71.Last Iris71.Certificate.Corridor.Section
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "v" => MvPolynomial.X
variable {P : Ideal R} {axis : Bool} {F : R} {d : ℕ}
variable {f : JetRing} {i j : ℕ}
def lastW : Fin 5 → Fin 5 := ![0,1,3,4,2]
def lastJet : Fin 3 → Fin 5 := ![0,1,4]
def firstPair : Fin 2 → Fin 4 := ![0,1]
theorem end_base (P : Ideal R) : base (n:=4) (view lastW P) = planeIdeal P := by
  have he : lastW ∘ (Fin.castSucc : Fin 4 → Fin 5) = planeVar := by
    funext i;fin_cases i <;> rfl
  rw [base,incl,nested,he]
  rfl
theorem end_dim (hp : P.IsPrime) : dim (view lastW P) = dim P :=
  full_dim hp _ (fun i => ⟨(![0,1,4,2,3] : Fin 5 → Fin 5) i,by fin_cases i <;> rfl⟩)
theorem last_roll (f : JetRing) :
    roll Ω 4 (rename lastJet f) =
      Polynomial.map (rename firstPair : PairRing →ₐ[Ω] Ring4).toRingHom (roll Ω 2 f) := by
  let h := (roll Ω 4).toAlgHom.comp (rename lastJet)
  let h' := (Polynomial.mapAlgHom (rename firstPair)).comp (roll Ω 2).toAlgHom
  have he : h = h' := by
    ext i : 1
    change roll Ω 4 (rename lastJet (v i)) =
      Polynomial.map (rename firstPair : PairRing →ₐ[Ω] Ring4).toRingHom (roll Ω 2 (v i))
    induction i using Fin.lastCases with
    | last =>
      rw [rename_X,roll_X,Polynomial.map_X]
      exact roll_X (n:=4)
    | cast i =>
      rw [rename_X]
      have hv : lastJet i.castSucc = (firstPair i).castSucc := by fin_cases i <;> rfl
      rw [hv,←rename_X Fin.castSucc (firstPair i),roll_rename,←rename_X Fin.castSucc i,
        roll_rename,Polynomial.map_C]
      exact (congrArg Polynomial.C (rename_X firstPair i).symm)
  exact AlgHom.congr_fun he f
theorem jet_free (hp : Parent P false) (hv : dim (planeIdeal P) = 2)
    (q : JetLaw P f i j) : degreeOf 2 (fromJet f) = 0 := by
  have hP : (view lastW P).IsPrime := hp.prime.comap _
  have hd : dim (base (n:=4) (view lastW P)) < dim (view lastW P) := by
    rw [end_base,hv,end_dim hp.prime,hp.size]
    decide
  have hm : rename lastJet f ∈ view lastW P := by
    have he : lastW ∘ lastJet = xSlot slots := by funext k;fin_cases k <;> rfl
    rw [view,Ideal.mem_comap,rename_rename,he];exact q.mem
  rw [←cylinder_of_dim hP hd,end_base,cylinder_mem,last_roll] at hm
  have hn : roll Ω 2 f ≠ 0 := fun h => q.prime.ne_zero (by
    rw [(map_eq_zero_iff _ (roll Ω 2).injective).mp h,map_zero])
  let M := (roll Ω 2 f).natDegree
  let a := (roll Ω 2 f).coeff M
  have hu : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hn
  have hh : fromPair a ∈ P := by
    have he : planeVar ∘ firstPair = pairVar := by funext k;fin_cases k <;> rfl
    have h := hm M
    rw [Polynomial.coeff_map,planeIdeal,Ideal.mem_comap] at h
    change rename planeVar (rename firstPair a) ∈ P at h
    rw [rename_rename,he] at h
    exact h
  have ht : fromPair a ≠ 0 := (map_ne_zero_iff _ (rename_injective _ pair_inj)).mpr hu
  have hi : Fixed (fromPair a) :=
    ⟨pair_excludes a 3 (by decide),pair_excludes a 4 (by decide)⟩
  exact Nat.eq_zero_of_le_zero ((var_dvd 2 ((q.test hp hi).mp hh) ht).trans
    (pair_excludes a 2 le_rfl).le)
end Iris71.Geo.Hollow
end
end

/- IrisEchoLinked -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
theorem Parent.projection {axis : Bool} (hp : Parent P axis) :
    dim (planeIdeal P) = 2 ∨ (dim (planeIdeal P) = 3 ∧ ∃ F d, PlaneLaw P F d) := by
  have hl := Hollow.plane_lower hp
  have hu : dim (planeIdeal P) ≤ 3 :=
    (dim_pullback (MvPolynomial.rename planeVar : MvPolynomial (Fin 4) Ω →ₐ[Ω] R)
      hp.prime).trans hp.size.le
  by_cases h : dim (planeIdeal P) = 2
  · exact .inl h
  have he : dim (planeIdeal P) = 3 := by omega
  exact .inr ⟨he,plane_law hp.prime hp.size he⟩
end Iris71.Geo
end
end
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Still
open Koala73.Geometry MvPolynomial Finset Flow Ruling Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
local notation "ι" => algebraMap (Polynomial L) BaseField
open scoped Classical
variable {H : Raw} {i : ℕ} {x : Fin 5 → BaseField} {y : Polynomial L}
variable {d a : ℕ} {Γ : Finset K} {g : Decoders} {s : K}
theorem correct72 (hx : ∀ i : Fin 5, i ≠ 0 → dX (x i) = 0) (hz : eval x H = 0)
    (hy : x 0 = ι y) (hb : eval x (den H) ≠ 0) (hi : i ≤ 136587) :
    eval x (num H i) = eval x (den H) ^ i * ι (Polynomial.hasseDeriv i y) := by
  have hL : eval x (loss H) = dX (eval x (den H)) := by
    apply mul_left_cancel₀ hb
    rw [←map_mul,← regular,exact_eval hx hz]
  induction i with
  | zero => rw [num,eval_X,hy,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
  | succ i ih =>
    rw [num,map_mul,eval_C,map_sub,exact_eval hx hz,map_mul,map_mul,map_natCast,hL,ih (by omega),
      dX_mul,dX_pow,Motor.hasse_step]
    apply mul_left_cancel₀ (Motor.succ_ne72 hi)
    rw [←mul_assoc,mul_inv_cancel₀ (Motor.succ_ne72 hi),one_mul]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.add_sub_cancel,Nat.cast_succ,pow_succ]
      ring
theorem senses72 (hz : ∀ z ∈ Γ, eval (pair g s z) (down (includeRaw H)) = 0)
    (hb : ∀ z ∈ Γ, eval (pair g s z) (down (includeRaw (den H))) ≠ 0) :
    Tuned.Reads (pair g s) g Γ (down (includeRaw (den H))) (fun i => down (includeRaw (num H i))) 136587 := by
  intro z hm i hi
  have he := hz z hm
  have hn := hb z hm
  rw [short_eval,map_eq_zero_iff _ (algebraMap BaseField Ω).injective] at he
  rw [short_eval,map_ne_zero_iff _ (algebraMap BaseField Ω).injective] at hn
  rw [short_eval,short_eval,correct72 (short_zero g s z) he (y:=liftPoly (g z)) rfl hn hi,map_mul,map_pow,
    liftPoly,Polynomial.hasseDeriv_map]
  rfl
theorem ladder72 (h : Bound H d 0 ![a,0]) (hd : 1 ≤ d) (ha : 1 ≤ a) :
    Tuned.Ladder ⊥ (panel d a) (down (includeRaw (den H)))
      (fun i => down (includeRaw (num H i))) := by
  refine ⟨panel_good ..,?_⟩
  intro J _ _ hj
  obtain ⟨i,hi⟩ := coord_moves hj
  obtain ⟨U,he,hU⟩ := panel_coord hd ha i
  refine ⟨down U,by rw [he];exact hi,?_⟩
  exact Tuned.Quill.descend_fit (Tuned.fits_box (Nat.zero_le _) hU (den_tile h) (fun i _ => num_tile h hd i))
end Iris71.Geo.Still
end
end
/- IrisStillSupport -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Still
open Koala73.Geometry MvPolynomial Finset Flow Ruling Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {H : Raw} {d a : ℕ} {f : PairRing} {Γ : Finset K} {g : Decoders} {s z : K}
theorem up_omit (f : PairRing) (i : Fin 5) (hi : i = 1 ∨ i = 2 ∨ i = 4) :
    degreeOf i (up f) = 0 := by
  by_contra h
  obtain ⟨j,_,he⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
  subst i
  fin_cases j <;> revert hi <;> decide
theorem up_first (f : PairRing) : degreeOf 3 (up f) = degreeOf 0 f :=
  degreeOf_rename_of_injective Radial.scalar_inj 0
theorem up_second (f : PairRing) : degreeOf 0 (up f) = degreeOf 1 f :=
  degreeOf_rename_of_injective Radial.scalar_inj 1
theorem lift_bound (l : Lift (up f) H) :
    Bound H (degreeOf 1 f) 0 ![degreeOf 0 f,0] := by
  apply bound_iff.mpr
  intro m hm
  rw [←raw_support] at hm
  have hu := l.small hm
  have h₀ := degreeOf_le_iff.mp (up_second f).le m hu
  have h₁ := degreeOf_le_iff.mp (up_omit f 1 (.inl rfl)).le m hu
  have h₂ := degreeOf_le_iff.mp (up_omit f 2 (.inr (.inl rfl))).le m hu
  have h₃ := degreeOf_le_iff.mp (up_first f).le m hu
  have h₄ := degreeOf_le_iff.mp (up_omit f 4 (.inr (.inr rfl))).le m hu
  exact ⟨by omega,by omega,h₃,h₄⟩
theorem up_down (h : Bound H d 0 ![a,0]) : up (down (includeRaw H)) = includeRaw H := by
  have hh : ∀ i : Fin 5, i = 1 ∨ i = 2 ∨ i = 4 → degreeOf i (includeRaw H) = 0 := by
    intro i hi
    rw [raw_var]
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mpr
    intro m hm
    have hu := bound_iff.mp h m hm
    change _ ∧ _ ∧ _ ∧ m 4 ≤ 0 at hu
    rcases hi with rfl|rfl|rfl <;> omega
  obtain ⟨p,hp⟩ := Radial.scalar_pre (hh 2 (.inr (.inl rfl))) (hh 1 (.inl rfl))
    (hh 4 (.inr (.inr rfl)))
  change up p = includeRaw H at hp
  rw [←hp,down_up]
theorem down_degrees (h : Bound H d 0 ![a,0]) :
    degreeOf 0 (down (includeRaw H)) ≤ a ∧ degreeOf 1 (down (includeRaw H)) ≤ d := by
  rw [←up_first,←up_second,up_down h,raw_var,raw_var]
  refine ⟨degreeOf_le_iff.mpr (fun _ hm => (bound_iff.mp h _ hm).2.2.1),?_⟩
  exact degreeOf_le_iff.mpr fun _ hm =>
    le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)) (bound_iff.mp h _ hm).1
theorem down_sample (l : Lift (up f) H) (hz : aeval (pair g s z) f = 0) :
    eval (pair g s z) (down (includeRaw H)) = 0 := by
  rw [← aeval_eq_eval,← pair_eval,up_down (lift_bound l),raw_eval]
  exact (congrArg _ (l.zeros _ _ _ ((pair_eval ..).trans hz))).trans (map_zero _)
end Iris71.Geo.Still
end
end

/- IrisStillPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Still
open Koala73.Geometry MvPolynomial Finset Flow Ruling Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {H : Raw} {d a : ℕ} {f : PairRing} {Γ : Finset K} {g : Decoders} {s z : K}
variable {h : ℕ} {t : Finset K}
theorem derivative_cut (l : Lift (up f) H) (hd : f ∣ down (includeRaw H))
    (hu : 0 < degreeOf 1 f) (hl : degreeOf 1 f < p7000) :
    ¬ f ∣ down (includeRaw (pderiv 0 H)) := by
  have h := lift_bound l
  have hn : down (includeRaw H) ≠ 0 :=
    fun he => l.ne ((up_down h).symm.trans (by rw [he,map_zero]))
  have he := ((down_degrees h).2).antisymm (var_dvd 1 hd hn)
  have ht : degreeOf 0 (includeRaw H) = degreeOf 1 f := by
    rw [← up_down h,up_second,he]
  have hw : pderiv 0 (includeRaw H) ≠ 0 :=
    pderiv_ne_zero_of_natCast_ne_zero _ _ (by rw [ht];exact nat_ne hu hl)
  have hb : includeRaw (pderiv 0 H) = pderiv 0 (includeRaw H) :=
    (pderiv_map ..).symm
  have hz := up_down (u_bound h)
  have hx : down (includeRaw (pderiv 0 H)) ≠ 0 :=
    fun he => hw (hb.symm.trans (hz.symm.trans (by rw [he,map_zero])))
  intro ha
  have hc := var_dvd 1 ha hx
  rw [←up_second (down (includeRaw (pderiv 0 H))),hz,hb] at hc
  have hh := hc.trans (degreeOf_pderiv_le_sub_one ..)
  rw [ht] at hh
  omega
theorem price (hg : Ruling.Tuned.Agreement g s t h) (hh : h ≤ 5516) (hs : Γ ⊆ t)
    (hf : Prime f) (hj : dim (Ideal.span {f}) = 1)
    (ha : 1 ≤ degreeOf 0 f) (hu : 1 ≤ degreeOf 1 f) (hl : degreeOf 1 f < p7000)
    (hz : ∀ z ∈ Γ, aeval (pair g s z) f = 0) :
    (Γ.card:ℚ) ≤ 526922 * (degreeOf 0 f:ℚ) * degreeOf 1 f := by
  have hn : up f ≠ 0 := fun he => hf.ne_zero ((down_up f).symm.trans (by rw [he,map_zero]))
  obtain ⟨H,l⟩ := choose_lift hn
  have hF := lift_bound l
  have hv (z) (hm : z ∈ Γ) := down_sample l (hz z hm)
  by_cases hd : f ∣ down (includeRaw H)
  case neg =>
    have ht := intersection (Γ:=Γ) (pair_inj g s).injOn hf hd le_rfl le_rfl
      (down_degrees hF).1 (down_degrees hF).2 hz
      (fun z hm => by rw [aeval_eq_eval];exact hv z hm)
    apply ht.trans
    gcongr
    norm_num
  let D := down (includeRaw (pderiv 0 H))
  let bad (z : K) := aeval (pair g s z) D = 0
  let L := Γ.filter bad
  let U := Γ.filter (fun z => ¬bad z)
  have hu' : U ⊆ Γ := filter_subset _ _
  have hB (z) (hm : z ∈ U) :
      eval (pair g s z) (down (includeRaw (den H))) ≠ 0 := by
    have he : aeval (pair g s z) D ≠ 0 := (mem_filter.mp hm).2
    rw [aeval_eq_eval] at he
    rw [den,map_pow,map_pow,map_pow]
    exact pow_ne_zero _ he
  have ht := intersection (Γ:=L) (pair_inj g s).injOn hf (derivative_cut l hd hu hl) le_rfl le_rfl
    (down_degrees (u_bound hF)).1 (down_degrees (u_bound hF)).2
    (fun z hm => hz z (mem_filter.mp hm).1) (fun z hm => (mem_filter.mp hm).2)
  have hr := senses72 (fun z hm => hv z (hu' hm)) hB
  have hi := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have hc := (ladder72 hF hu ha).total hg hh (hu'.trans hs) hr hB (pair_inj g s).injOn
    hi bot_le hj (fun z hm => by
      rw [mem_zeroLocus_iff]
      intro p hp
      obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hp
      rw [map_mul,hz z (hu' hm),zero_mul])
  have hm : (L.card:ℚ)+U.card = Γ.card := by exact_mod_cast card_filter_add_card_filter_not bad
  have hx := (panel_area hf.ne_zero le_rfl le_rfl)
  rw [List.replicate_succ,List.replicate_zero,pow_one] at hc
  linarith only [ht,hm,hx,hc]
end Iris71.Geo.Still
end
end


section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Hollow
open Koala73.Geometry MvPolynomial Finset Flow Ruling Atlas71 Atlas71.Multi Atlas71.Last
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "v" => MvPolynomial.X
variable {P : Ideal R} {axis : Bool} {F : R} {d : ℕ}
open Still
variable {f : PairRing} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ}
theorem no_single (hp : P.IsPrime) (hf : F ∈ P) (hn : F ≠ 0)
    (i : Fin 5) (hi : Nonconstant P i) (hs : ∀ j : Fin 5, j ≠ i → degreeOf j F = 0) :
    False := by
  let e := slotsT.trans (Equiv.swap 4 i)
  let k : Fin 1 → Fin 5 := fun _ => i
  have he : e (.inr 0) = i := Equiv.swap_apply_left (4:Fin 5) i
  have hm : seedPoly e Ω 0 = v i := congrArg v he
  have hu : independent e P := single_independent e hp (by rw [hm];exact hi)
  have hh : (aeval (R:=Ω) (seedPoly e Ω)) = rename k := by
    ext j : 1
    rw [aeval_X,rename_X]
    fin_cases j
    exact hm
  rw [independent,hh] at hu
  obtain ⟨p,rfl⟩ := exists_rename_eq_of_vars_subset_range F k
    (fun _ _ _ => Subsingleton.elim ..) (by
      intro j hj
      exact ⟨0,(show j = i from Classical.byContradiction fun h => mem_vars_iff_degreeOf_ne_zero.mp hj
        (hs j h)).symm⟩)
  change p ∈ view k P at hf
  rw [view,hu,Ideal.mem_bot] at hf
  exact hn (by rw [hf,map_zero])
theorem pair_dim (hp : Parent P axis) (hf : Prime f) (hm : up f ∈ P) :
    dim (Ideal.span {f}) = 1 := by
  let J := Ideal.span {f}
  have hi : J.IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have hd := (NZ.bot hf.ne_zero).cut_dim (n:=1) (by simp)
  rw [bot_sup_eq] at hd
  by_contra hn
  have hz : dim J = 0 := by change dim J ≤ 1 at hd;change dim J ≠ 1 at hn;omega
  let : J.IsPrime := hi
  let : Module.Finite Ω (PairRing ⧸ J) :=
    moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hz
  let π := Ideal.Quotient.mkₐ Ω J
  obtain ⟨a,ha⟩ := closed_const (IsIntegral.of_finite Ω (π (v 1))).isAlgebraic
  have hh : v 1-MvPolynomial.C a ∈ J := by
    rw [←Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
    exact ha
  have he : J ≤ P.comap up := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm)
  have ht := he hh
  rw [Ideal.mem_comap,up,map_sub,rename_X,rename_C] at ht
  exact hp.value a ht
theorem scalar_price (hp : Parent P axis) (hf : Prime F) (hm : F ∈ P)
    (hw : degreeOf 2 F = 0) (hy : planeY F = 0) (hb : planeB F = 0)
    (hd : planeX F < p7000) (pk : Ruling.Tuned.Agreement g s t h) (hl : h ≤ 5516)
    (hs : Γ ⊆ t) (hz : On g s P Γ) :
    (Γ.card:ℚ) ≤ 526922*(planeA F:ℚ)*planeX F := by
  have hu : 0 < degreeOf 0 F := by
    by_contra! he
    apply no_single hp.prime hm hf.ne_zero 3 (seed_first hp.seeds)
    intro i hi
    fin_cases i
    · exact Nat.eq_zero_of_le_zero he
    · exact hy
    · exact hw
    · exact (hi rfl).elim
    exact hb
  have ha : 0 < degreeOf 3 F := by
    by_contra! he
    apply no_single hp.prime hm hf.ne_zero 0 hp.value
    intro i hi
    fin_cases i
    · exact (hi rfl).elim
    · exact hy
    · exact hw
    · exact Nat.eq_zero_of_le_zero he
    exact hb
  have hx : degreeOf 0 F ≤ planeX F := by
    apply degreeOf_le_iff.mpr
    intro m hh
    exact le_trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      (show m 0+m 1+m 2 ≤ planeX F from Finset.le_sup (f:=jetF slots) hh)
  obtain ⟨f,hf'⟩ := Radial.scalar_pre hw hy hb
  change up f = F at hf'
  have hn : f ≠ 0 := fun he => hf.ne_zero (hf'.symm.trans (by rw [he,map_zero]))
  subst F
  have hi := (Ideal.isPrime_span_singleton_of_prime hf).comap up
  rw [up,pull_span Radial.scalar_inj] at hi
  have hq := (Ideal.span_singleton_prime hn).mp hi
  rw [up_first] at ha
  rw [up_second] at hu hx
  have ht := Still.price pk hl hs hq (pair_dim hp hq hm) ha hu (hx.trans_lt hd)
    (fun z hΓ => (pair_eval ..).symm.trans (hz z hΓ _ hm))
  unfold planeA
  rw [up_first]
  exact ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hx) (by positivity))
end Iris71.Geo.Hollow
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
namespace Sheet
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset Module
open K1_14 (L)
open Soft.Twist (p)
open scoped Classical Polynomial
variable {e : ℕ}
theorem Station.cubic_bill72 (A : Station 2 2 e) (D h : ℕ) :
    A.bill 41 (27*e+(47000000000-e)) D h 23 6 ≤
      192*(27*e+(47000000000-e)+1) + 252*e + (if A.slope ≠ true then 7569*e+285*(47000000000-e)+285 else 0) := by
  refine (A.bill_le ..).trans ?_
  cases hs : A.slope
  · have h₀ : A.fee₀ 41 23 6 = 477 := by
      simp only [fee₀,orders,extra,width,charge,hs,Bool.false_eq_true,ite_false]
      decide
    have h₁ : A.fee₁ 41 23 6 = 126 := by
      simp only [fee₁,orders,extra,width,charge,power,hs,Bool.false_eq_true,ite_false]
      decide
    rw [h₀,h₁,ite_eq_left (by decide)]
    omega
  · have h₀ : A.fee₀ 41 23 6 = 192 := by
      simp only [fee₀,orders,extra,width,charge,hs,ite_true]
      decide
    have h₁ : A.fee₁ 41 23 6 = 252 := by
      simp only [fee₁,orders,extra,width,charge,power,hs,ite_true]
      decide
    rw [h₀,h₁,ite_eq_right (by decide),add_zero]
theorem cubic_slack72 {e b D f : ℕ} (he : 32000000000 ≤ e) (hb : 1004 ≤ b)
    (hd : D ≤ 131071 + b) (hf : f ≤ 262144) :
    262144*(192*(27*e+(47000000000-e)+1)+252*e) + f*(7569*e+285*(47000000000-e)+285) +
      (Pole.size 41 (27*e+(47000000000-e)) 1 b + Pole.size 41 (27*e+(47000000000-e)) p b) + (27*e+(47000000000-e)+1)*(D*861) <
      (27*e+(47000000000-e)+1)*(42*(41*b+41*b+(178315*23+f*6))) := by
  rw [size41,size41]
  unfold Soft.Twist.p
  have hde := Nat.mul_le_mul_right e hd
  have hfe := Nat.mul_le_mul_right e hf
  have hbe := Nat.mul_le_mul_left (b-1004) he
  rw [Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at hbe
  have hm₁ := Nat.mul_le_mul_right 32000000000 hb
  have hm₂ := Nat.mul_le_mul_right e hb
  have hprod : b*32000000000 + 1004*e ≤ b*e + 1004*32000000000 := by omega
  have ht : 47000000000 ≤ e+(47000000000-e) := by omega
  have hdt := Nat.mul_le_mul_right (47000000000-e) hd
  have hft := Nat.mul_le_mul_right (47000000000-e) hf
  have hbt := Nat.mul_le_mul_right (47000000000-e) hb
  linarith only [hd,hde,hf,hfe,hprod,he,hb,ht,hdt,hft,hbt,Nat.zero_le (47000000000-e)]
def budgetHeight72 (b f : ℕ) := 41*b+41*b+(178315*23+f*6)
theorem cubic_budget72 (A : I → Station 2 2 e) {b D : ℕ} (he : 32000000000 ≤ e)
    (hb : 1004 ≤ b) (hd : D ≤ 131071 + b) :
    (∑ i, (A i).bill 41 (27*e+(47000000000-e)) D (budgetHeight72 b (residue A)) 23 6) +
      (Pole.size 41 (27*e+(47000000000-e)) 1 b + Pole.size 41 (27*e+(47000000000-e)) p b) <
      finrank L (Series 41 (27*e+(47000000000-e)) D (budgetHeight72 b (residue A))) := by
  have hw : residue A ≤ 262144 := by
    unfold residue
    exact (card_filter_le _ _).trans (by rw [card_univ,IRSProfile.card_index])
  refine lt_of_le_of_lt (Nat.add_le_add_right (sum_le_sum fun i _ =>
    Station.cubic_bill72 (A i) _ _) _) ?_
  rw [sum_add_distrib,sum_const,card_univ,IRSProfile.card_index,smul_eq_mul,
    ← sum_filter,sum_const,smul_eq_mul]
  exact Nat.lt_of_add_lt_add_right ((cubic_slack72 he hb hd hw).trans_le (finrank_lower41 ..))
end Sheet
end Quartz72
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
open Sheet
variable {e : ℕ}
theorem Input.cubic_station72 (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (A : I → Station 2 2 e) (he : 32000000000 ≤ e)
    (hx : ∀ i, (A i).x = anchor i) (hy : ∀ i, (A i).y = symbol r i)
    (hw : ∀ z ∈ Γ, ∀ i, (A i).covers (liftPoly (g z)) (algebraMap K L z)) :
    Γ.card ≤ 9639*e+357*(47000000000-e)+41 := by
  have hinj : Function.Injective (fun i => (A i).x) := by
    exact (fun i j hij => anch_injective ((hx i).symm.trans (hij.trans (hx j))))
  have hb : 1004 ≤ B.natDegree := by
    have := h.lower
    omega
  obtain ⟨P,R,hP,hR,hpr,hu,hv,hz⟩ := posts h
  have hp : avoids P A := fun i => by rw [hx]; exact hu i
  have hr : avoids R A := fun i => by rw [hx]; exact hv i
  let D := 131071 + B.natDegree - a
  let L₀ := budgetHeight72 B.natDegree (residue A)
  obtain ⟨H,hn,h₀,h₁,h₂,h₃,hh⟩ := interpolation_poles P R A hinj hp hr hpr 41 (27*e+(47000000000-e)) D 23 6
    178315 L₀ (by rw [hP,hR]; exact le_rfl)
    (by rw [hP,hR]; exact cubic_budget72 A he hb (Nat.sub_le ..))
  have he' : ∀ z ∈ Γ, eval (Curve.scalarPoint g z) H = 0 := by
    intro z hz'
    obtain ⟨hw₁,hw₂⟩ := hz z (hΓ hz')
    apply hh g z _ _ (hw z hz') hw₁ hw₂
    · exact Polynomial.natDegree_map_le.trans (h.degree z (hΓ hz'))
    · rw [score_eq hx hy]
      exact h.hits z (hΓ hz')
  have := h.scalar_small hΓ hn h₁ h₂ h₀ h₃ (by decide) (by decide) he'
  omega
end Quartz72
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
open Sheet Sheet.Six
variable {P : Panel} {H : Law} {d : Exp} {E i j : ℕ}
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem raw_law72 (hn : H ≠ 0) (hm : degreeOf 2 H < p)
    (hx : jetDegree H ≤ 2) (hv : degreeOf 1 H ≤ 1) (he : seedDegree H ≤ E)
    (hc : Counts g Γ H) :
    ∃ P : Panel, P ≠ 0 ∧ jdeg P ≤ 2 ∧ degreeOf 1 P ≤ 1 ∧ degreeOf 3 P ≤ E ∧
      Solves (raw g) Γ P := by
  obtain ⟨P,b,hb,h₀,h₁,h₂,h₃⟩ := clear_exists (pack H) (pack_degree2 H)
  have hp : P ≠ 0 := by
    intro hz
    rw [hz,map_zero] at h₀
    exact mul_ne_zero (C_ne_zero.mpr hb) (pack_ne hm hn) h₀.symm
  refine ⟨P,hp,h₁.trans ((pack_jdeg H).trans hx),h₂.trans ((pack_degree1 H).trans hv),
    h₃.trans ((pack_degree3 H).trans he),?_⟩
  intro z hz
  apply RatFunc.algebraMap_injective L
  rw [raw,← embed_eval,map_zero,h₀,map_mul,lifted,pack_eval]
  exact mul_eq_zero_of_right _ (hc z hz)
theorem weak_law72 (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : H ≠ 0) (hv : degreeOf 1 H ≤ 1) (hm : degreeOf 3 H = 0)
    (hx : jetDegree H ≤ 3) (hl : degreeOf 0 (pderiv 1 H) ≤ 1)
    (he : seedDegree H ≤ E) (hE : 32000000000 ≤ E)
    (hc : Counts g Γ H) : Γ.card ≤ 9639*E+357*(47000000000-E)+41 := by
  let f (z : Γ) := liftPoly (g z)
  let l (z : Γ) := algebraMap K L z
  have ht (i : I) : Six.Allowed f l (anchor i) (symbol r i) E := by
    exact Six.allowed_of_value6 (f := f) (a := l) (entries_low_ne hn hm he hx hl hv)
      (fun z => Six.entries_apply he hx hl hv (hc z z.property)) _ _
  unfold Six.Allowed at ht
  choose A hx hy hw using ht
  exact h.cubic_station72 hΓ A hE hx hy fun z hz i => hw i ⟨z,hz⟩
theorem raw_weak72 (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : P ≠ 0) (hv : degreeOf 1 P ≤ 1) (hx : jdeg P ≤ 3) (ht : Thin P)
    (he : degreeOf 3 P ≤ E) (hE : 32000000000 ≤ E)
    (hf : Solves (raw g) Γ P) : Γ.card ≤ 9639*E+357*(47000000000-E)+41 :=
  weak_law72 h hΓ (place_ne hn) ((place_deg₁ P).trans hv) (place_deg₃ P)
    ((place_jdeg P).trans hx) (place_slope ht) ((place_seed P).trans he) hE (place_count hf)
theorem degreeTwo72 (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hn : H ≠ 0) (hm : degreeOf 2 H < p) (hx : jetDegree H ≤ 2) (hv : degreeOf 1 H ≤ 1)
    (he : seedDegree H ≤ 32000000000) (hc : Counts g Γ H) : Γ.card ≤ 313803000000041 := by
  obtain ⟨P,hp,hx,hv,hz,hs⟩ := raw_law72 hn hm hx hv he hc
  exact raw_weak72 h hΓ hp hv (hx.trans (by decide))
    (thin_of hv (by have := slope_deg P; omega)) hz le_rfl hs
end Pressure
end Quartz72
end
end
/- AtlasDivOffset71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
namespace DivisorBox
variable {u v α β m : ℕ}
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Koala6971.Order2 (Source2)
variable {g : Decoders} {w₀ : K} {Γ : Finset K} {h : ℕ} {U₁ : Submodule K1_14.L Source2}
variable {w a₀ b₀ : ℕ}
variable {D : ℕ} {t : ℚ}
variable {A₀ : Finset (Ideal R)} {φ : Ideal R → R}
variable {V₀ : Finset K}
open Soft.Twist (σ)
open MvPolynomial (eval aeval degreeOf_le_iff)
open K1_14 (liftPoly)
open Koala7000.IsolatedJet22J (Poly4)
variable {Δ : Finset K} {z₀ : K}
open Slope Flow
open Quartz72 (Law jetDegree Counts)
theorem extract_plane72 (hn : F ≠ 0) (hs : degreeOf 2 F = 0)
    (hz : ∀ z ∈ Δ, aeval (point g w₀ z) F = 0) :
    ∃ G : Law, G ≠ 0 ∧ jetDegree G ≤ planeX F ∧
      degreeOf 1 G ≤ planeY F ∧ degreeOf 2 G ≤ planeA F ∧
      degreeOf 3 G ≤ planeB F ∧ Counts g Δ G := by
  obtain ⟨H,l⟩ := choose_lift hn
  have hd (i : Fin 5) : degreeOf i (includeRaw H) ≤ degreeOf i F :=
    degreeOf_le_iff.mpr fun m hm => degreeOf_le_iff.mp le_rfl m (l.small hm)
  have hv : degreeOf 1 F ≤ planeY F := le_rfl
  have hw : degreeOf 2 H = 0 := by
    rw [←raw_var];exact Nat.eq_zero_of_le_zero ((hd 2).trans hs.le)
  obtain ⟨G,hG⟩ := physical_pre hw
  have hg : G ≠ 0 := by
    intro hh
    exact l.ne (by rw [← hG,hh,map_zero])
  refine ⟨offset (moveSeeds w₀) G,(map_ne_zero_iff _ (translate (moveSeeds w₀)).injective).mpr hg,
    ?_,?_,?_,?_,?_⟩
  · change Quartz71.jetDegree (offset (moveSeeds w₀) G) ≤ _
    rw [offset_width,← embed_width,hG]
    exact Finset.sup_mono l.small
  · rw [offset_degree,← embed_degree,hG]
    exact (hd 1).trans hv
  · rw [offset_degree,← embed_degree,hG]
    exact hd 3
  · rw [offset_degree,← embed_degree,hG]
    exact hd 4
  intro z hz'
  change eval (Quartz71.point g z) (offset (moveSeeds w₀) G) = 0
  apply coeffIn.injective
  rw [← embed_eval,hG,raw_eval,l.zeros _ _ _ (hz z hz'),map_zero,map_zero]
end DivisorBox
end Iris71.Geo
end
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 23000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}

structure Live72 (g : Decoders) (w : K) (t Γ : Finset K) (h : ℕ) (P : Ideal R) (r : Entry) : Prop where
  parent : Parent P (isAxis P)
  cover : On g w P Γ
  subset : Γ ⊆ t
  data : Tuned.Agreement g w t h
  span : Span72 h
  count : r.N*Settlement.scale ≤ Γ.card
  reserve : r.N*Settlement.scale+586300000000*r.H+41700000000*r.J ≤ Γ.card
  base : degreeG P ≤ r.G
  first : degreeI P ≤ 4*Lines.B*(r.H-r.G/2)
  second : degreeJ P ≤ 4*Lines.A*(r.J-r.G/2)
  axisScale : isAxis P = true →
    10751/1000*degreeG P ≤ r.G ∧ 10751/1000*degreeI P ≤ 4*Lines.B*(r.H-r.G/2) ∧
    10751/1000*degreeJ P ≤ 4*Lines.A*(r.J-r.G/2)
  front : r.G/2 ≤ r.H
  back : r.G/2 ≤ r.J
  left : r.H ≤ 1460
  right : r.J ≤ 1460
  high : val 6000000*r.H < r.N
  wide : val 3030000*r.J < r.N
  ordinary : isAxis P = false → degreeG P = r.G ∧
    degreeI P = 4*Lines.B*(r.H-r.G/2) ∧ degreeJ P = 4*Lines.A*(r.J-r.G/2)

namespace Live72
variable (q : Live72 g w t Γ h P r)
include q

theorem degrees : 0 ≤ r.G ∧ r.G ≤ 2920 ∧ 0 ≤ r.H ∧ 0 ≤ r.J := by
  have h0 := (degreeG_nn q.parent).trans q.base
  exact ⟨h0, by linarith only [q.front,q.left],
    (div_nonneg h0 (by decide)).trans q.front,(div_nonneg h0 (by decide)).trans q.back⟩

theorem banStatic (hm : F ∈ P) (hn : F ≠ 0) (hf : MvPolynomial.degreeOf 2 F = 0)
    (hs : Fixed F) (hx : (planeX F:ℚ) ≤ 234*r.H) : False := by
  have hu := hx.trans (mul_le_mul_of_nonneg_left q.left (by norm_num))
  have hl : planeX F < p7000 := by
    exact_mod_cast hu.trans_lt (show (234:ℚ)*1460 < p7000 by norm_num [p7000])
  have hon := static_plane_count72 q.data q.span q.subset hn hf hs hl (fun z hz => q.cover z hz _ hm)
  have hc := q.count.trans hon
  have hp := mul_le_mul hx hu (Nat.cast_nonneg _) (mul_nonneg (by norm_num) q.degrees.2.2.1)
  have hi := q.high
  norm_num [Dual.val,Dual.unit,rat] at hi
  unfold Settlement.scale at hc
  linarith only [hi,hc,hp,q.degrees.2.2.1]

theorem banScalar (hm : F ∈ P) (hn : Prime F) (hf : MvPolynomial.degreeOf 2 F = 0)
    (hy : planeY F = 0) (hb : planeB F = 0) (hx : (planeX F:ℚ) ≤ 22000)
    (ha : (planeA F:ℚ) ≤ 1000*r.J) : False := by
  have hl : planeX F < p7000 := by
    exact_mod_cast hx.trans_lt (show (22000:ℚ) < p7000 by norm_num [p7000])
  have hon := Hollow.scalar_price q.parent hn hm hf hy hb hl q.data q.span.high q.subset q.cover
  have hc := q.count.trans hon
  have hp := mul_le_mul ha hx (Nat.cast_nonneg _) (mul_nonneg (by norm_num) q.degrees.2.2.2)
  have hi := q.wide
  norm_num [Dual.val,Dual.unit,rat] at hi
  unfold Settlement.scale at hc
  linarith only [hi,hc,hp,q.degrees.2.2.2]

theorem hollow (hv : dim (planeIdeal P) = 2) :
    isAxis P = true ∧ ∃ F d, PlaneLaw (Hollow.swapped P) F d ∧ F ∈ P ∧ planeY F = 0 ∧
      1 ≤ planeB F := by
  obtain ⟨F,d,p,hy,hf⟩ := Hollow.swapped_law q.parent hv
  have hs := Hollow.scalar_heights q.parent hv p
  by_cases hb : planeB F = 0
  · have hx := (Hollow.scalar_degree q.parent p).trans (q.base.trans q.degrees.2.1)
    have ha := hs.2.trans q.second
    norm_num [θ,Lines.A] at hx ha
    exact (q.banScalar hf p.prime p.free hy hb (by linarith only [hx])
      (by linarith only [ha,q.degrees.1,q.degrees.2.2.2])).elim
  refine ⟨?_,F,d,p,hf,hy,by omega⟩
  have hi : 0 < degreeI P :=
    (mul_pos (show 0 < θ/2 by norm_num [θ]) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb))).trans_le hs.1
  by_contra hn
  have pa := q.parent
  rw [Bool.eq_false_iff.mpr hn] at pa
  obtain ⟨f,i,j,b⟩ := jet_law pa
  have hw := Hollow.jet_free pa hv b
  have hu := jet_size b hi
  rw [← jet_width] at hu
  have hh := q.first
  norm_num [Link.c,θ,Lines.B] at hu hh
  exact q.banStatic b.mem b.prime.ne_zero hw (fixed_jet f)
    (by linarith only [hu,hh,q.degrees.1,q.degrees.2.2.1])

theorem planar (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) :
    (planeX F:ℚ) ≤ 4*r.G ∧ (planeA F:ℚ) ≤ 260*(r.J-r.G/2) ∧
    (planeB F:ℚ) ≤ 23*(r.H-r.G/2) ∧
    (1 ≤ planeB F ∨ (1 ≤ planeA F ∧ 1 ≤ planeY F)) := by
  have hd : (1:ℚ) ≤ d := by exact_mod_cast p.pos
  have hpos : 0 ≤ 2*θ-θ^2 := by norm_num [θ]
  have hu := (p.fee_le q.parent.size).trans q.base
  have hi := (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (Nat.cast_nonneg (planeB F)) hd) hpos).trans
      ((p.lowerI q.parent.prime q.parent.size hv).trans q.first)
  have hj := (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (Nat.cast_nonneg (planeA F)) hd) hpos).trans
      ((p.lowerJ q.parent.prime q.parent.size hv).trans q.second)
  norm_num [θ,Plane.fee,Lines.A,Lines.B] at hu hi hj
  have hx : (planeX F:ℚ) ≤ 4*r.G := by
    linarith only [hu,Nat.cast_nonneg (α:=ℚ) (planeY F),q.degrees.1]
  have ha : (planeA F:ℚ) ≤ 260*(r.J-r.G/2) := by linarith only [hj,q.back]
  have hb : (planeB F:ℚ) ≤ 23*(r.H-r.G/2) := by linarith only [hi,q.front]
  refine ⟨hx,ha,hb,?_⟩
  by_cases he : planeB F = 0
  · by_cases h₀ : planeA F = 0
    · exact (q.banStatic p.mem p.prime.ne_zero p.free ⟨h₀,he⟩
        (by linarith only [hx,q.front,q.degrees.1])).elim
    by_cases hy : planeY F = 0
    · exact (q.banScalar p.mem p.prime p.free hy he (by linarith only [hx,q.degrees.2.1])
        (by linarith only [ha,q.degrees.1,q.degrees.2.2.2])).elim
    exact Or.inr ⟨by omega,by omega⟩
  exact Or.inl (by omega)

end Live72
end Iris71.Certificate.Corridor.Section
end
end
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 23000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Auction Iris71.Dual
open scoped Classical
variable {g : Decoders} {w : K} {t Γ Δ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable {N : Net Ω (Fin 5)} {G C M f k : ℕ} {E : ℚ} {D : Interval.Terms E}
variable {L : Layers (value M)} {i j : Bin} {cut : K → Ideal R} {b : QuotePanel}

theorem Regular.allowance72 (q : Regular N C i j g w t Δ cut)
    (s : Selection N G C E L f (Settlement.lane k) i j)
    (hp : P ∈ sponsors N C i Δ cut) (hn : P ≠ ⊥)
    (o : OpenGroup b (postedRow N C i D Δ cut P)) :
    let y := postedRow N C i D Δ cut P
    y.N*Settlement.scale+586300000000*y.H+41700000000*y.J ≤ (fiber Δ (home N C i cut) P).card := by
  let y := postedRow N C i D Δ cut P
  have ha : 0 ≤ ∑ A ∈ mine (kids Δ cut) (seating N C i) P, adjustment N C i A := by
    apply sum_nonneg
    intro A hA
    have hc := q.kid (mem_filter.mp hA).1
    unfold adjustment
    split
    · exact surfaceLoss_nn hc.2.2.1
    next hn =>
      have hd := (hc.2.2.2.resolve_right (fun h => hn h.1)).2.size
      have h₁ : 0 ≤ lineR A := mixed_nonneg (l:=[T]) (by simpa [ProperList] using T_good) hd.le
      have h₂ := lineN_nn hd.le
      have h₃ := lineH_nn hd.le
      have h₄ : 0 ≤ timeL (closeTime i N C (seating N C i A)) := by
        have h₅ := (seated N C i A).low q.time hc.1 hc.2.2.1
        norm_num [timeL,lastAt,value,rat] at h₅ ⊢
        linarith only [h₅]
      unfold lineError
      positivity
  have hb : 0 ≤ y.H := by
    simp only [y,postedRow,registerRow,ite_eq_right hn]
    exact firstProjection.actual_nn s.survey.scale.large (q.sponsor hp hn).1
  have hy : 0 < y.N := (mul_nonneg (Dual.val_nn _) hb).trans_lt o.2.2.1
  have hv : reserveAt E P = 586300000000*y.H + 41700000000*y.J := by
    simp only [y,postedRow,registerRow,reserveAt,posted,ite_eq_right hn]
  have hc : 586300000000*y.H + 41700000000*y.J ≤ max 0 (chargedAt N C i E Δ cut P) :=
    hv.ge.trans ((le_add_of_nonneg_right ha).trans (le_max_right ..))
  dsimp only
  rw [add_assoc]
  apply (add_le_add le_rfl hc).trans
  unfold y at hy
  unfold postedRow registerRow at hy ⊢
  simp only at hy ⊢
  unfold netSamples at hy ⊢
  rw [max_eq_right ((lt_max_iff.mp hy).resolve_left (lt_irrefl _)).le]
  rw [div_mul_cancel₀ _ Settlement.Frame.scale_pos.ne',sub_add_cancel]

theorem Regular.live72 (q : Regular N C i j g w t Δ cut)
    (s : Selection N G C E L f (Settlement.lane k) i j) (d : Limits M k D)
    (ha : Tuned.Agreement g w t h) (hs : Span72 h) (he : 10751/1000 ≤ E)
    (hp : P ∈ sponsors N C i Δ cut) (hn : P ≠ ⊥)
    (o : OpenGroup b (postedRow N C i D Δ cut P)) :
    Live72 g w t (fiber Δ (home N C i cut) P) h P (postedRow N C i D Δ cut P) := by
  have p := (q.sponsor hp hn).1
  have hl := q.projection_limits s d hp
  have h₀ := s.survey.scale.large
  have h₁ := degreeG_nn p
  have hm : 1 ≤ multiplier (isAxis P) E := by unfold multiplier;split <;> first | exact le_rfl | linarith only [he]
  have h₂ : 0 ≤ degreeI P := by
    change 0 ≤ firstProjection.I P
    exact div_nonneg (mixed_nonneg ((repeat_pair jet_good firstProjection.gu).cons jet_good) p.size.le) (by norm_num)
  have h₃ : 0 ≤ degreeJ P := by
    change 0 ≤ secondProjection.I P
    exact div_nonneg (mixed_nonneg ((repeat_pair jet_good secondProjection.gu).cons jet_good) p.size.le) (by norm_num)
  refine ⟨p,q.sponsors_on,fun z hz => q.sub (fiber_mem.mp hz).1,ha,hs,?_,q.allowance72 s hp hn o,?_,?_,?_,?_,?_,?_,
    hl.1,hl.2.1,o.2.2.1,o.2.2.2,?_⟩
  · exact (le_div_iff₀ Settlement.Frame.scale_pos).mp (netSamples_le _ _)
  · simp only [postedRow,registerRow,ite_eq_right hn]
    exact le_mul_of_one_le_left h₁ hm
  · simp only [postedRow,registerRow,ite_eq_right hn]
    let u := multiplier (isAxis P) E
    change degreeI P ≤ 4*Lines.B*(u*(degreeG P/2+degreeI P/(4*Lines.B))-u*degreeG P/2)
    apply (le_mul_of_one_le_left h₂ hm).trans_eq
    change u*degreeI P = _
    norm_num [Lines.B];ring
  · simp only [postedRow,registerRow,ite_eq_right hn]
    let u := multiplier (isAxis P) E
    change degreeJ P ≤ 4*Lines.A*(u*(degreeG P/2+degreeJ P/(4*Lines.A))-u*degreeG P/2)
    apply (le_mul_of_one_le_left h₃ hm).trans_eq
    change u*degreeJ P = _
    norm_num [Lines.A];ring
  · simp only [postedRow,registerRow,ite_eq_right hn]
    intro ax
    have ht : 10751/1000 ≤ multiplier (isAxis P) E := by rw [multiplier,if_pos ax];exact he
    let u := multiplier (isAxis P) E
    refine ⟨mul_le_mul_of_nonneg_right ht h₁,?_,?_⟩
    · change _ ≤ 4*Lines.B*(u*(degreeG P/2+degreeI P/(4*Lines.B))-u*degreeG P/2)
      apply (mul_le_mul_of_nonneg_right ht h₂).trans_eq
      change u*degreeI P = _
      norm_num [Lines.B];ring
    change _ ≤ 4*Lines.A*(u*(degreeG P/2+degreeJ P/(4*Lines.A))-u*degreeG P/2)
    apply (mul_le_mul_of_nonneg_right ht h₃).trans_eq
    change u*degreeJ P = _
    norm_num [Lines.A];ring
  · simp only [postedRow,registerRow,ite_eq_right hn]
    exact first_half P _ h₀ p
  · simp only [postedRow,registerRow,ite_eq_right hn]
    exact second_half P _ h₀ p
  intro no
  simp only [postedRow,registerRow,ite_eq_right hn,no]
  refine ⟨(one_mul _).symm,?_,?_⟩
  · change degreeI P = 4*Lines.B*(1*(degreeG P/2+degreeI P/(4*Lines.B))-1*degreeG P/2)
    norm_num [Lines.B];ring
  change degreeJ P = 4*Lines.A*(1*(degreeG P/2+degreeJ P/(4*Lines.A))-1*degreeG P/2)
  norm_num [Lines.A];ring
end Iris71.Certificate.Corridor.Section
end
end
section
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Auction Iris71.Dual
open MvPolynomial (degreeOf aeval)
open scoped Classical
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable (q : Live72 g w t Γ h P r)
include q

theorem input72 : ∃ u B V J a, Quartz72.Input u g t B V J a w := by
  obtain ⟨u,B,V,J,a,ch,hit,ha⟩ := q.data
  have := q.span.low
  have := q.span.high
  refine ⟨u,B,V,J,a,ch,hit,?_,?_⟩ <;> have := q.span.low <;> omega

theorem shortValue {D : ℕ} (hm : ∀ z ∈ Γ, aeval (point g w z) F = 0)
    (hn : F ≠ 0) (hf : degreeOf 2 F = 0) (hy : planeY F = 0)
    (ha : planeA F < p7000) (hx : planeX F ≤ D) (hd : 2 ≤ D) (hu : D ≤ 448) :
    10000*Γ.card ≤ 10000*D + 10000*(planeA F+p7000*planeB F) +
      89000*(D-1)*(planeA F+p7000*planeB F) := by
  obtain ⟨u,B,V,J,a,i⟩ := q.input72
  obtain ⟨G,hG,hx',hy',ha',hb',hc⟩ := DivisorBox.extract_plane72 hn hf hm
  exact i.value_small q.subset hG ((Quartz72.degree0_jetDegree G).trans (hx'.trans hx))
    (Nat.eq_zero_of_le_zero (hy'.trans hy.le)) (ha'.trans_lt ha)
    (by unfold Quartz72.seedDegree; exact Nat.add_le_add ha' (Nat.mul_le_mul_left _ hb')) hd hu hc

theorem banShort (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hy : planeY F = 0) : 137 ≤ planeX F := by
  by_contra! hx
  obtain ⟨_,ha,hb,h⟩ := q.planar hv p
  have h₀ : 1 ≤ planeB F := h.resolve_right fun k => by omega
  have h₁ : (1:ℚ) ≤ planeB F := by exact_mod_cast h₀
  have ha' : planeA F < p7000 := by
    have hb' : (planeA F:ℚ) ≤ 400000 := by linarith only [ha,q.degrees.1,q.right]
    exact_mod_cast hb'.trans_lt (show (400000:ℚ) < p7000 by norm_num [p7000])
  have he := q.shortValue (D:=136) (fun z hz => q.cover z hz _ p.mem) p.prime.ne_zero
    p.free hy ha' (by omega) (by decide) (by decide)
  have hv' := Nat.cast_le (α:=ℚ) |>.mpr he
  norm_num [p7000] at hv'
  have high := q.high
  have wide := q.wide
  norm_num [Dual.val,Dual.unit,rat] at high wide
  have hc := q.count
  unfold Settlement.scale at hc
  linarith only [h₁,ha,hb,hv',high,wide,hc,q.degrees.1,q.degrees.2.2.2]

theorem dropLift {H : Flow.Raw} (p : PlaneLaw P F d) (hy : planeY F = 1)
    (hx : planeX F ≤ 6) (ha : planeA F ≤ 450000) (hb : planeB F ≤ 30)
    (l : Flow.Lift F H) (h₀ : ¬ F ∣ Flow.includeRaw H) : Γ.card ≤ 15000000000000 := by
  have hi (i : Fin 5) : degreeOf i (Flow.includeRaw H) ≤ degreeOf i F :=
    MvPolynomial.degreeOf_le_iff.mpr fun m hm => MvPolynomial.degreeOf_le_iff.mp le_rfl m (l.small hm)
  have hu : planeX (Flow.includeRaw H) ≤ planeX F := Finset.sup_mono l.small
  let R₀ := Slope.det F (Flow.includeRaw H)
  have hA : planeA R₀ ≤ 900000 := (Slope.det_degree 3).trans
    ((Nat.add_le_add ha ((hi 3).trans ha)).trans (by decide))
  have hB : planeB R₀ ≤ 60 := (Slope.det_degree 4).trans
    ((Nat.add_le_add hb ((hi 4).trans hb)).trans (by decide))
  have hW : degreeOf 2 R₀ = 0 :=
    Nat.eq_zero_of_le_zero ((Slope.det_degree 2).trans (by have := hi 2;rw [p.free] at *;omega))
  have hY := Slope.det_free hy.le ((hi 1).trans hy.le)
  have hX := Slope.det_width hx (hu.trans hx)
  have hn := Slope.det_ne p.prime hy h₀
  have hz (z) (hz : z ∈ Γ) : aeval (point g w z) R₀ = 0 := by
    have hF := q.cover z hz F p.mem
    dsimp only [R₀]
    rw [Slope.det,map_sub,map_mul,map_mul,Flow.raw_eval,
      l.zeros _ _ _ hF,hF,map_zero,mul_zero,zero_mul,sub_self]
  have hq := q.shortValue (D:=11) hz hn hW hY (hA.trans_lt (by decide)) hX (by decide) (by decide)
  unfold p7000 at hq
  omega

theorem lowCount (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hx : planeX F ≤ 4) (hy : planeY F = 1) (hb : 1 ≤ planeB F)
    (h₂ : planeB F ≤ 20) (h₃ : planeX F = 4 → planeB F ≤ 5) :
    r.N ≤ Dual.val 417619641 := by
  have ha : planeA F ≤ 450000 := by
    have hd := (q.planar hv p).2.1
    exact_mod_cast (show (planeA F:ℚ) ≤ 450000 by linarith only [hd,q.right,q.degrees.1])
  have ht : Γ.card ≤ 392000*(p7000*5+450100) := by
    obtain ⟨H,l⟩ := Flow.choose_lift p.prime.ne_zero
    by_cases he : F ∣ Flow.includeRaw H
    · obtain ⟨G,j⟩ := Slope.represent l he p q.cover
      obtain ⟨u,B,V,J,a,i⟩ := q.input72
      by_cases h₁ : planeX F = 4
      · exact (i.wide_quartic q.subset j.irred (j.width.trans_le hx) (j.slope.trans hy)
          (j.first.trans_le ha) (j.second.symm ▸ hb) (j.second.trans_le (h₃ h₁)) j.samples).trans
          (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by have := j.first;omega) _))
      have hq : Quartz72.seedDegree G + 7 ≤ 42614578667 := by
        have h₄ := j.second.trans_le h₂
        have h₅ := j.first.trans_le ha
        unfold Quartz72.seedDegree Soft.Twist.p
        omega
      exact (i.general_cubic q.subset (by decide) j.irred.ne_zero
        (j.first.trans_le ha |>.trans_lt (by decide)) (j.width.trans_le (by omega))
        (j.slope.trans hy).le hq j.samples).trans (by decide)
    exact (q.dropLift p hy (hx.trans (by decide)) ha (h₂.trans (by decide)) l he).trans (by decide)
  have hh := q.reserve.trans (Nat.cast_le (α:=ℚ) |>.mpr ht)
  have hg := (p.one_le q.parent.size (by omega)).trans q.base
  norm_num [Settlement.scale,p7000] at hh
  norm_num [Dual.val,Dual.unit,rat]
  linarith only [hh,hg,q.front,q.degrees.2.2.2]
end Iris71.Certificate.Corridor.Section.Live72
end
end
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz72
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open Soft.Twist (p)
open Koala7000.IsolatedJet22J (p7000)
open Koala7014.RevisedJet22J (lamMode1 Kcost1)
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}

theorem Curve.cost1700 {d k : ℕ} (hd : d ≤ 1700) (hk : k ≤ 136587) :
    1000 * lamMode1 178315 k (d,0,0,0) < 129 * p7000 ∧
    Kcost1 178315 k (d,0,0,0) ≤ 94000 := by
  have hl : lamMode1 178315 k (d,0,0,0) ≤ 26140651 := by
    apply (lam_mono hk).trans
    unfold lamMode1; dsimp only; split_ifs <;> omega
  constructor
  · change _ < 274861129857
    omega
  unfold Kcost1
  dsimp only
  apply max_le (by decide)
  set n := 129 * p7000 - 1000 * lamMode1 178315 k (d,0,0,0)
  have h : 248720478857 ≤ n := by
    change 248720478857 ≤ 274861129857 - _
    omega
  have hp : 0 < n := by omega
  rw [Nat.div_le_iff_le_mul_add_pred (Nat.mul_pos hp hp)]
  change 40000 * 274861129857 * (274861129857+n) + n*n - 1 ≤ _
  have h₂ : 40000 * 274861129857 * (274861129857+n) ≤ 94000 * (n*n) := by
    have hx := Nat.mul_le_mul_right n h
    nlinarith only [h,hx]
  omega

theorem Input.value1700 (h : Input r g t B V F a w) (hΓ : Γ ⊆ t) {H : Law}
    (hn : H ≠ 0) {D E : ℕ} (hd : degreeOf 0 H ≤ D) (hv : degreeOf 1 H = 0)
    (hm : degreeOf 2 H < p) (he : seedDegree H ≤ E) (hhi : D ≤ 1699)
    (hh : Counts g Γ H) :
    10000 * Γ.card ≤ 10000*D + 10000*E + 94000*(D+1)*E := by
  obtain ⟨heps,hk⟩ := Curve.cost1700 (d:=D+1) (k:=131071+(B.natDegree-a)) (by omega)
    (by have := h.upper;omega)
  refine h.scalar_cost hΓ (pack_ne hm hn)
    (Nat.eq_zero_of_le_zero ((pack_degree1 H).trans hv.le)) (pack_degree2 H)
    ((pack_degree0 H).trans hd) ((pack_degree3 H).trans he) (by omega) (by omega)
    (hhi.trans_lt (by decide)) heps hk ?_
  intro z hz
  rw [pack_scalar hv]
  exact hh z hz
end Quartz72
end

noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Auction Iris71.Dual
open MvPolynomial (degreeOf)
open scoped Classical
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable (q : Live72 g w t Γ h P r)
include q

theorem scalarAxis (axis : isAxis P = true) (hn : F ≠ 0) (hm : F ∈ P)
    (hf : degreeOf 2 F = 0) (hy : planeY F = 0)
    (hx : θ/2*(planeX F:ℚ) ≤ degreeG P) (ha : θ/2*(planeA F:ℚ) ≤ degreeJ P)
    (hb : θ/2*(planeB F:ℚ) ≤ degreeI P) :
    False := by
  obtain ⟨hg,hi,hj⟩ := q.axisScale axis
  norm_num [Lines.A,Lines.B,θ] at hi hj hx ha hb
  have hx' : (planeX F:ℚ) ≤ 57/100*r.G := by linarith only [hx,hg,q.degrees.1]
  have ha' : (planeA F:ℚ) ≤ 81*r.J := by linarith only [ha,hj,q.degrees.1,q.degrees.2.2.2]
  have hb' : (planeB F:ℚ) ≤ 714/100*(r.H-r.G/2) := by linarith only [hb,hi,q.front]
  have hx₀ : (planeX F:ℚ) ≤ 1699 := by linarith only [hx',q.degrees.2.1]
  have ha₀ : (planeA F:ℚ) ≤ 120000 := by linarith only [ha',q.right]
  have h₀ : planeA F < p7000 := by
    exact_mod_cast ha₀.trans_lt (show (120000:ℚ) < p7000 by norm_num [p7000])
  obtain ⟨u,B,V,J,a,i⟩ := q.input72
  obtain ⟨G,hG,hxG,hyG,haG,hbG,hc⟩ := DivisorBox.extract_plane72 hn hf (fun z hz => q.cover z hz _ hm)
  have hu := i.value1700 (E:=planeA F+p7000*planeB F) q.subset hG
    ((Quartz72.degree0_jetDegree G).trans hxG) (Nat.eq_zero_of_le_zero (hyG.trans hy.le))
    (haG.trans_lt h₀) (Nat.add_le_add haG (Nat.mul_le_mul_left _ hbG)) (by exact_mod_cast hx₀) hc
  have h₁ := mul_le_mul hx₀ ha' (Nat.cast_nonneg _) (by norm_num)
  have h₂ := mul_le_mul hx' hb' (Nat.cast_nonneg _) (mul_nonneg (by norm_num) q.degrees.1)
  have hs := q.reserve
  have ht := Nat.cast_le (α:=ℚ) |>.mpr hu
  norm_num [p7000] at ht
  have high := q.high
  norm_num [Dual.val,Dual.unit,rat] at high
  have hh := mul_le_mul_of_nonneg_right q.left q.degrees.2.2.1
  unfold Settlement.scale at hs
  linarith only [ht,hs,h₁,h₂,hx',ha',hb',q.degrees.1,q.degrees.2.2.1,q.degrees.2.2.2,
    q.front,sq_nonneg (r.H-r.G),sq_nonneg r.H,high,hh]

theorem shortAxis (hv : dim (planeIdeal P) = 2) :
    False := by
  obtain ⟨axis,F,d,p,hf,hy,hb⟩ := q.hollow hv
  obtain ⟨hi,hj⟩ := Hollow.scalar_heights q.parent hv p
  exact q.scalarAxis axis p.prime.ne_zero hf p.free hy (Hollow.scalar_degree q.parent p) hj hi

theorem flatAxis (axis : isAxis P = true) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hy : planeY F = 0) : False := by
  have hval (n : ℕ) : θ/2*(n:ℚ) ≤ (2*θ-θ^2)*((d:ℚ)*n) :=
    (mul_le_mul_of_nonneg_right (by norm_num [θ] : θ/2 ≤ 2*θ-θ^2) (Nat.cast_nonneg n)).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (by exact_mod_cast p.pos)) (by norm_num [θ]))
  apply q.scalarAxis axis p.prime.ne_zero p.mem p.free hy _
    ((hval _).trans (p.lowerJ q.parent.prime q.parent.size hv))
    ((hval _).trans (p.lowerI q.parent.prime q.parent.size hv))
  have h₁ := p.fee_le q.parent.size
  rw [Plane.fee,hy,Nat.cast_zero,mul_zero,add_zero] at h₁
  unfold θ at *
  linarith only [h₁,Nat.cast_nonneg (α:=ℚ) (planeX F)]
end Iris71.Certificate.Corridor.Section.Live72
end
end
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Auction Iris71.Dual
open scoped Classical
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable (q : Live72 g w t Γ h P r)
include q

theorem axisCubic (axis : isAxis P = true) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hy : planeY F = 1) : 4 ≤ planeX F := by
  by_contra! hx
  obtain ⟨hg,hi,_⟩ := q.axisScale axis
  have h₁ := p.fee_le q.parent.size
  have h₂ := (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (Nat.cast_nonneg (planeB F)) (by exact_mod_cast p.pos : (1:ℚ) ≤ d))
    (by norm_num [θ] : 0 ≤ 2*θ-θ^2)).trans (p.lowerI q.parent.prime q.parent.size hv)
  rw [Plane.fee,hy,Nat.cast_one] at h₁
  norm_num [Lines.B,θ] at h₁ h₂ hi
  have hv₁ : 10751/1000 ≤ r.G := by linarith only [hg,p.one_le q.parent.size (by omega)]
  have hb : (planeB F:ℚ) ≤ 214/100*(r.H-r.G/2) := by linarith only [h₂,hi,q.front]
  have ha : planeA F ≤ 450000 := by
    have hd := (q.planar hv p).2.1
    exact_mod_cast (show (planeA F:ℚ) ≤ 450000 by linarith only [hd,q.right,q.degrees.1])
  obtain ⟨u,B,V,J,a,i⟩ := q.input72
  obtain ⟨G,hG,hxG,hyG,haG,hbG,hc⟩ := DivisorBox.extract_plane72 p.prime.ne_zero p.free
    (fun z hz => q.cover z hz _ p.mem)
  have he : Quartz72.seedDegree G ≤ 450000+Soft.Twist.p*planeB F :=
    Nat.add_le_add (haG.trans ha) (Nat.mul_le_mul_left _ hbG)
  have hs := q.count
  have ht := q.high
  norm_num [Dual.val,Dual.unit,rat] at ht
  unfold Settlement.scale at hs
  have hq := haG.trans_lt (ha.trans_lt (show 450000 < Soft.Twist.p by decide))
  by_cases h₀ : planeX F ≤ 2 ∧ planeB F ≤ 14
  · have he' := Quartz72.Pressure.degreeTwo72 i q.subset hG hq (hxG.trans h₀.1)
      (hyG.trans hy.le) (he.trans (by unfold Soft.Twist.p;omega)) hc
    have h₃ := Nat.cast_le (α:=ℚ) |>.mpr he'
    push_cast at h₃
    linarith only [h₃,ht,hs,hv₁,q.front]
  have hs' := i.general_cubic q.subset (E:=p7000*max (planeB F) 20+450010)
    (by unfold p7000;omega) hG hq (hxG.trans (by omega)) (hyG.trans hy.le)
    (by unfold p7000 Soft.Twist.p at *;omega) hc
  have h₃ := Nat.cast_le (α:=ℚ) |>.mpr hs'
  norm_num [p7000] at h₃
  have h₄ : ((46999549990 - 2130706433 * max (planeB F) 20 : ℕ) : ℚ) ≤ 4385421330 := by
    exact_mod_cast (show 46999549990 - 2130706433 * max (planeB F) 20 ≤ 4385421330 by omega)
  by_cases hb₀ : 20 ≤ planeB F
  · have hu : (20:ℚ) ≤ planeB F := by exact_mod_cast hb₀
    rw [max_eq_left hu] at h₃
    linarith only [h₃,h₄,ht,hs,hv₁,hb,hu]
  have hu : (planeB F:ℚ) ≤ 20 := by exact_mod_cast (show planeB F ≤ 20 by omega)
  rw [max_eq_right hu] at h₃
  rcases lt_or_ge (planeX F) 3 with u|u
  · have hv' : (15:ℚ) ≤ planeB F := by exact_mod_cast (show 15 ≤ planeB F by omega)
    linarith only [h₃,h₄,ht,hs,hv₁,hb,hv']
  have hv' : (3:ℚ) ≤ planeX F := by exact_mod_cast u
  linarith only [h₃,h₄,ht,hs,hg,h₁,hv',q.front]

theorem cuts (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) :
    (planeX F:ℚ) ≤ 4*r.G ∧ (planeA F:ℚ) ≤ 260*(r.J-r.G/2) ∧
    (planeB F:ℚ) ≤ 23*(r.H-r.G/2) ∧
    (1 ≤ planeB F ∨ (1 ≤ planeA F ∧ 1 ≤ planeY F)) ∧
    (planeY F = 0 → 137 ≤ planeX F) ∧
    (isAxis P = true → 1 ≤ planeY F ∧ (planeY F = 1 → 4 ≤ planeX F)) ∧
    Dual.val 15000000 ≤ r.G := by
  obtain ⟨hx,ha,hb,hm⟩ := q.planar hv p
  have h₀ := q.banShort hv p
  refine ⟨hx,ha,hb,hm,h₀,fun h => ⟨Nat.pos_of_ne_zero (q.flatAxis h hv p),q.axisCubic h hv p⟩,?_⟩
  have h₁ : (1:ℚ) ≤ planeX F := by
    exact_mod_cast (show 1 ≤ planeX F by have := p.xy;omega)
  norm_num [Dual.val,Dual.unit,rat]
  linarith only [h₁,hx]

theorem plane :
    dim (planeIdeal P) = 3 ∧ ∃ F d, PlaneLaw P F d := by
  rcases q.parent.projection with hv|h
  · exact (q.shortAxis hv).elim
  exact h
end Iris71.Certificate.Corridor.Section.Live72
end
end

section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {J C : Ideal R} {F : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h l w M N : ℕ} {x m n g η : ℚ}
theorem direct_weight72 (ht : Tuning72 P h) (hc : 2*max (59900+(P.L₀:ℚ)) ((510+P.L₀)/θ) ≤ P.L₂)
    (hm : n ≤ m) (hn : 0 ≤ n) (hg : Plane.fee θ m n ≤ g)
    (hl : (l:ℚ) ≤ 2*m) (hw : (w:ℚ) ≤ 2*n) :
    ((jetCeiling71 h:ℚ)+510)*l+59390*w ≤ P.L₂*g := by
  have hu := Link.high_weight (B:=510+P.L₀) (R:=59900+P.L₀) Dual.slope (by positivity)
    (by linarith) hl hw hm hn hg
  have hg' := hn.trans ((Dual.slope.le_fee hm).trans hg)
  have hy := mul_le_mul_of_nonneg_right ((Nat.cast_le (α:=ℚ)).mpr ht.value) (Nat.cast_nonneg l)
  unfold Link.weight Link.factor at hu
  linarith only [hu,hy,mul_le_mul_of_nonneg_right hc hg']
end Iris71.Geo
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {J C : Ideal R} {F : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h l w M N : ℕ} {x m n g η : ℚ}
theorem Flow.Branch.line_bill72 (q : Flow.Branch C F) (hp : C.IsPrime)
    (hs : Nonconstant C 3) (hl : C ≤ J) (hj : J.IsPrime) (hd : dim J = 1)
    (he : pEquation ∈ J) (hs' : Nonconstant J 3) (hu : Nonconstant J 0) (hn : lineN J < p7000)
    (hz : On G s J Γ) (pk : Packet72 G s t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t)
    (hc : 2*max (59900+(P.L₀:ℚ)) ((510+P.L₀)/θ) ≤ P.L₂) (hg : Plane.fee θ m n ≤ g) (hM : (M:ℚ) = 2*m) (hN : (N:ℚ) = 2*n)
    (hb : Plane.DirectBox (planeX F) (planeY F) (lineN J) m n) :
    reciprocal (P.L₂*g) * Γ.card ≤
      (2*m-2*n)*mixed J [axisU]+(2*n-1)*mixed J [frame 1 1] := by
  obtain ⟨A,hA,hy,hx,ha⟩ := q.over hp hs
  apply via_line hj hd hs'
  intro E _ _ _ _ _ f hf
  apply via_line (show (projected true J).IsPrime from hj.comap _)
    (projected_line hj hd hs' true) (projected_varies hs' true)
  intro E' _ _ _ _ _ f' hf'
  have b : Plane.DirectBox (Plane.total A) A.natDegree (finrank (Generic 1) E') m n := by
    rw [hx,hy,← hf'.degree]
    exact ⟨hb.one,hb.order,hb.horizontal,hb.vertical,hb.more,(line_projection_le hj hd hs' true).trans hb.size⟩
  obtain ⟨l,w,hl₀,hw₀,hl₁,hw₁,hfit⟩ := b.caps hM hN
  have hv : 0 < A.natDegree := by exact_mod_cast (show (0:ℚ) < A.natDegree from lt_of_lt_of_le (by norm_num) b.one)
  have hr := hfit.span hA (hf'.plane_zero (hl q.mem) q.free ha) hv (hf'.adjoin_pair he)
  have htop : lifted f' l w = ⊤ := top_unique (hr.ge.trans (lift_plane f'))
  have hn₀ : 0 ≤ n := (Nat.cast_nonneg _).trans hb.vertical
  have hx := direct_weight72 (l:=l) (w:=w) ht hc hb.more hn₀ hg
    (by linarith only [hl₁]) (by linarith only [hw₁])
  have hs₀ := hf.flat_span (d:=l) (w:=w) hf' htop
  simp only [flatCaps,ite_true] at hs₀
  have hbill := hf.flat_weighted72 (w:=w) (d:=l) (x:=P.L₂*g) hd.le hu hz pk ht hΓ hn hw₀ hl₀ hx hs₀
  exact hbill.trans (direct_caps hd.le hl₁ hw₁)
end Iris71.Geo
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Plane (takeUV insertUV Triple)
local notation "v" => MvPolynomial.X
local notation "Biv" => Polynomial (Polynomial (Generic 1))
local notation "Quad" => MvPolynomial (Fin 4) (Generic 1)
local notation "toFour" => (rename Fin.castSucc : Triple (Generic 1) →ₐ[Generic 1] Quad)
variable {J C : Ideal R} {F Q : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h d : ℕ} {x m n g η D : ℚ}
theorem Branch.scalar_bill72 (q : Branch C F) (hp : C.IsPrime)
    (hs : Nonconstant C 3) (hy : planeY F = 0) (hl : C ≤ J) (hj : J.IsPrime) (hd : dim J = 1)
    (hs' : Nonconstant J 3) (hu : Nonconstant J 0) (hn : lineN J < p7000)
    (hz : On G s J Γ) (pk : Packet72 G s t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t)
    (hx : (((jetCeiling71 h):ℕ):ℚ) * planeX F ≤ x) (hm : (planeX F:ℚ) ≤ D) :
    reciprocal x * Γ.card ≤ D*mixed J [axisU] := by
  apply via_line hj hd hs'
  intro E _ _ _ _ _ f hf
  have hv : 1 ≤ planeX F := by rw [q.value_degree hy];exact q.value_pos hp hs hy
  exact (hf.value_weighted72 hd.le hu hz pk ht hΓ hn hv hx
    ((q.scalar_poly hp hs hy hl hf).trans (Nat.le_succ _))).trans
    (mul_le_mul_of_nonneg_right hm (mixed_nonneg (proper1 axisU_good) hd.le))
theorem degree_bill72 (hj : J.IsPrime) (hd : dim J = 1) (hs' : Nonconstant J 3)
    (hu : Nonconstant J 0) (hn : lineN J < p7000) (hz : On G s J Γ)
    (pk : Packet72 G s t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t)
    (hD : 2 ≤ D) (hj' : lineN J ≤ D) :
    reciprocal (P.L₀ * D) * Γ.card ≤ (D-1)*mixed J [axisU] := by
  apply via_line hj hd hs'
  intro E _ _ _ _ _ f hf
  have h₁ : 1 ≤ ⌊D-1⌋₊ := Nat.le_floor (by push_cast;linarith only [hD])
  have h₂ := Nat.floor_le (by linarith only [hD] : 0 ≤ D-1)
  have hx : (((jetCeiling71 h):ℕ):ℚ)*⌊D-1⌋₊ ≤ P.L₀*D :=
    mul_le_mul (Nat.cast_le.mpr ht.value) (by linarith only [h₂]) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [hf.degree] at hj'
  have h₃ : finrank (Generic 1) E ≤ ⌊D-1⌋₊+1 := by
    apply Nat.sub_le_iff_le_add.mp
    apply Nat.le_floor
    rw [Nat.cast_sub (Module.finrank_pos (R:=Generic 1) (M:=E)),Nat.cast_one]
    linarith only [hj']
  exact (hf.value_weighted72 hd.le hu hz pk ht hΓ hn h₁ hx ((minpoly.natDegree_le _).trans h₃)).trans
    (mul_le_mul_of_nonneg_right h₂ (mixed_nonneg (proper1 axisU_good) hd.le))
end Iris71.Geo.Flow
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule MvPolynomial Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {J C : Ideal R} {F Q : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h d : ℕ} {x y m n g η D : ℚ}
inductive Fare72 (P : Phase) (m n g : ℚ) (x y : ℕ) : ℚ → ℚ → ℚ → Prop
  | high (hn : 1 ≤ n) (M N : ℕ) (hm : (M:ℚ) = 2*m) (hv : (N:ℚ) = 2*n) :
    Fare72 P m n g x y (P.L₂*g) (2*m-2*n) (2*n-1)
  | scalar (hn : n = 0) (hm : 2 ≤ m) :
    Fare72 P m n g x y (P.L₂*g) m (1/8)
  | low (hx : x ≤ 6) (hy : y ≤ 1) :
    Fare72 P m n g x y (P.L₀*lowDegree g) (lowDegree g-1) (1/8)
  | cut {D : ℚ} (hx : x ≤ 6) (hy : y ≤ 1) (hD : 7 ≤ D) (hd : D ≤ lowDegree g)
      (hf : 2*m+max 0 ((x:ℚ)-2)*n ≤ D) :
    Fare72 P m n g x y (P.L₀*lowDegree g) (D-1) (1/8)
theorem Fare72.prices {x y : ℕ} {k u l : ℚ} (q : Fare72 P m n g x y k u l) (hm : n ≤ m) (hg : 0 ≤ g) :
    0 ≤ k ∧ 0 ≤ u ∧ 1/8 ≤ l := by
  cases q with
  | high hn _ _ _ _ =>
    exact ⟨by positivity,by linarith only [hm],by linarith only [hn]⟩
  | scalar _ h => exact ⟨by positivity,by linarith only [h],le_rfl⟩
  | low _ _ =>
    have hh : 10 ≤ lowDegree g := le_max_left _ _
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (by linarith only [hh]),by linarith only [hh],le_rfl⟩
  | cut _ _ hD hd _ =>
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (by linarith only [hd,hD]),by linarith only [hD],le_rfl⟩
theorem low_cut {r xBound V : ℚ}
    (hb : V ≤ (xBound-1-1)*r+(1+1)*m) (hr : 0 ≤ r) (hn : r ≤ n)
    (hf : 2*m+max 0 (xBound-2)*n ≤ D) : V ≤ D := by
  have h₀ := mul_le_mul_of_nonneg_right (le_max_right (0:ℚ) (xBound-2)) hr
  have h₁ := mul_le_mul_of_nonneg_left hn (le_max_left (0:ℚ) (xBound-2))
  linarith only [h₀,h₁,hb,hf]
theorem LawBudget.cut_bill72 (b : LawBudget C F Q m n) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : C ≤ J) (hq : Q ∈ J) (hs : Nonconstant J 3) (hu : Nonconstant J 0)
    (hz : On G s J Γ) (pk : Packet72 G s t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t)
    (hx : planeX F ≤ 6) (hy : planeY F ≤ 1) (hD : 7 ≤ D) (hd' : D ≤ lowDegree g)
    (hf : 2*m+max 0 ((planeX F:ℚ)-2)*n ≤ D) :
    reciprocal (P.L₀ * lowDegree g) * Γ.card ≤ (D-1)*mixed J [axisU] := by
  have hn := b.small hj hd hl hq
  rcases b.cut.kind with ⟨hy',_,_⟩ | ⟨N,A,hc⟩
  · have hx' : (planeX F:ℚ) ≤ 6 := by exact_mod_cast hx
    exact b.branch.scalar_bill72 b.prime b.seed hy' hl hj hd hs hu hn hz pk ht hΓ
      (mul_le_mul (Nat.cast_le.mpr ht.value) (by linarith only [hx',hD,hd'])
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith only [hx',hD,hd'])
  have h₁ : planeY F = 1 := le_antisymm hy hc.vertical
  rw [h₁] at hc
  have h₂ := b.bound hc
  rw [Nat.cast_one] at h₂
  have h₃ := low_cut h₂ b.lower b.value hf
  apply le_trans (mul_le_mul_of_nonneg_right
    (reciprocal_anti (mul_le_mul_of_nonneg_left hd' (Nat.cast_nonneg P.L₀))) (Nat.cast_nonneg _))
  exact degree_bill72 hj hd hs hu hn hz pk ht hΓ (by linarith only [hD])
    ((component_cut b.prime b.size b.cut.proper hj hd hl hq (proper1 S_good) rfl
      (varied_good _) (varied_var _)).trans h₃)
theorem LawBudget.low_bill72 (b : LawBudget C F Q m n) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : C ≤ J) (hq : Q ∈ J) (hs : Nonconstant J 3) (hu : Nonconstant J 0)
    (hz : On G s J Γ) (pk : Packet72 G s t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t)
    (hg : Plane.fee θ m n ≤ g) (hx : planeX F ≤ 6) (hy : planeY F ≤ 1) :
    reciprocal (P.L₀ * lowDegree g) * Γ.card ≤ (lowDegree g-1)*mixed J [axisU] := by
  have hD : 10 ≤ lowDegree g := le_max_left _ _
  have hn := b.small hj hd hl hq
  rcases b.cut.kind with ⟨hy',_,_⟩ | ⟨N,D,hc⟩
  · have hx' : (planeX F:ℚ) ≤ 6 := by exact_mod_cast hx
    exact b.branch.scalar_bill72 b.prime b.seed hy' hl hj hd hs hu hn hz pk ht hΓ
      (mul_le_mul (Nat.cast_le.mpr ht.value) (by linarith only [hx',hD])
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by linarith only [hx',hD])
  have h₁ : planeY F = 1 := le_antisymm hy hc.vertical
  rw [h₁] at hc
  exact degree_bill72 hj hd hs hu hn hz pk ht hΓ (by linarith only [hD])
    ((component_cut b.prime b.size b.cut.proper hj hd hl hq (proper1 S_good) rfl
      (varied_good _) (varied_var _)).trans (b.low hc hx hg))
end Iris71.Geo.Flow
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {J C : Ideal R} {F Q : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h x y M N : ℕ} {m n g η D k u l : ℚ}
theorem LawBudget.value_bill72 (b : LawBudget C F Q m n) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : C ≤ J) (hq : Q ∈ J) (hs : Nonconstant J 3) (hu : Nonconstant J 0)
    (hz : On G s J Γ) (pk : Packet72 G s t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t)
    (hc : 2*max (59900+(P.L₀:ℚ)) ((510+P.L₀)/θ) ≤ P.L₂) (hg : Plane.fee θ m n ≤ g) (hy : planeY F = 0) :
    reciprocal (P.L₂*g) * Γ.card ≤ m*mixed J [axisU] := by
  have hs₁ : 0 ≤ m := le_trans (by norm_num) b.min
  have hs₂ := (Nat.cast_nonneg _).trans b.height
  have hh := direct_weight72 (l:=planeX F) (w:=0) ht hc b.order hs₂ hg
    (by linarith only [b.width,hs₁]) (by push_cast;linarith only [hs₂])
  rw [Nat.cast_zero,mul_zero,add_zero] at hh
  exact b.branch.scalar_bill72 b.prime b.seed hy hl hj hd hs hu (b.small hj hd hl hq)
    hz pk ht hΓ (by linarith only [hh,Nat.cast_nonneg (α:=ℚ) (planeX F)]) b.width
theorem LawBudget.horizontal72 (b : LawBudget C F Q m n) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : C ≤ J) (hq : Q ∈ J) (hs : Nonconstant J 3) (hu : Nonconstant J 0)
    (hz : On G s J Γ) (pk : Packet72 G s t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t)
    (hc : 2*max (59900+(P.L₀:ℚ)) ((510+P.L₀)/θ) ≤ P.L₂) (hg : Plane.fee θ m n ≤ g)
    (hx : planeX F ≤ x) (hy : planeY F ≤ y) (q : Fare72 P m n g x y k u l) :
    reciprocal k * Γ.card ≤ u*mixed J [axisU]+l*mixed J [frame 1 1] := by
  have h₀ := mixed_nonneg (proper1 axisU_good) hd.le
  have h₁ := h₀.trans (line_pair_le hd.le)
  cases q with
  | cut hx' hy' hD hd' hf =>
    have hle : max (0:ℚ) ((planeX F:ℚ)-2) ≤ max 0 ((x:ℚ)-2) :=
      max_le_max le_rfl (sub_le_sub (Nat.cast_le.mpr hx) le_rfl)
    have hn := b.lower.trans b.value
    have h₃ := (add_le_add (le_refl (2*m)) (mul_le_mul_of_nonneg_right hle hn)).trans hf
    exact (b.cut_bill72 hj hd hl hq hs hu hz pk ht hΓ (hx.trans hx') (hy.trans hy') hD hd' h₃).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) h₁))
  | low hx' hy' =>
    exact (b.low_bill72 hj hd hl hq hs hu hz pk ht hΓ hg (hx.trans hx') (hy.trans hy')).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) h₁))
  | scalar hn _ =>
    have hv : planeY F = 0 := Nat.eq_zero_of_le_zero
      (by exact_mod_cast b.height.trans_eq hn)
    exact (b.value_bill72 hj hd hl hq hs hu hz pk ht hΓ hc hg hv).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) h₁))
  | high hn M N hM hN =>
    rcases b.cut.kind with ⟨hv,_,_⟩ | ⟨a,d,hp⟩
    · apply (b.value_bill72 hj hd hl hq hs hu hz pk ht hΓ hc hg hv).trans
      linarith only [mul_nonneg (sub_nonneg.mpr b.min) h₀,mul_le_mul_of_nonneg_left
        (line_pair_le hd.le) (show 0 ≤ 2*n-1 by linarith only [hn])]
    exact b.branch.line_bill72 b.prime b.seed hl hj hd (hl b.graph) hs hu (b.small hj hd hl hq)
      hz pk ht hΓ hc hg hM hN (b.direct hp b.width b.height b.cut.proper hj hd hl hq)
end Iris71.Geo.Flow
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open MvPolynomial (aeval)
variable {J C Z₀ : Ideal R} {L : List (Ideal R)} {F Q : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h x y : ℕ} {m n g η k u l : ℚ}
theorem LawBudget.sum72 (b : LawBudget C F Q m n) (hz : On G s C Γ) (pk : Packet72 G s t h)
    (ht : Tuning72 P h) (hΓ : Γ ⊆ t) (hr : Clear C G s Γ) (hc : 2*max (59900+(P.L₀:ℚ)) ((510+P.L₀)/θ) ≤ P.L₂)
    (hg : Plane.fee θ m n ≤ g) (hx : planeX F ≤ x) (hy : planeY F ≤ y)
    (q : Fare72 P m n g x y k u l) :
    reciprocal k * Γ.card ≤ u*mixed C [varied Ω Q,axisU]+l*mixed C [varied Ω Q,frame 1 1]+
      reciprocal k*mixed C [varied Ω Q,S] := by
  obtain ⟨L,hL⟩ := proper_cut b.prime b.cut.proper (show dim C = 1+1 from b.size)
  have h₀ := q.prices b.order ((b.lower.trans b.value).trans ((Dual.slope.le_fee b.order).trans hg))
  have hl₀ := (reciprocal_eighth k).trans h₀.2.2
  have hl₁ := (reciprocal_nn k).trans hl₀
  apply le_trans _ (split_cost hL b.size h₀.2.1 hl₁ (reciprocal_nn k))
  apply div_sum hL b.prime b.size b.cut.proper hz
    (fun z hz' => b.cut.zeros _ _ _ (hz z hz' _ b.branch.mem)) (reciprocal_nn k)
  intro J hj Γ' hsub h'
  obtain ⟨hJ,hl,hf,hj'⟩ := hL.has J hj
  have hu := mixed_nonneg (proper1 axisU_good) hj'.le
  have hv := hu.trans (line_pair_le hj'.le)
  have hs := mul_nonneg (reciprocal_nn k) (lineN_nn hj'.le)
  by_cases h₃ : Nonconstant J 3
  · by_cases h₁ : Nonconstant J 0
    · exact (b.horizontal72 hJ hj' hl hf h₃ h₁ h' pk ht (hsub.trans hΓ) hc hg hx hy q).trans
        (le_add_of_nonneg_right hs)
    have hh := constant_value72 h' h₁ pk ht (hsub.trans hΓ)
    exact (mul_le_mul_of_nonneg_left (hh.trans (lineN_pos hJ hj' h₃)) (reciprocal_nn k)).trans
      (le_add_of_nonneg_left (add_nonneg (mul_nonneg h₀.2.1 hu) (mul_nonneg hl₁ hv)))
  have hh := (hr.weaken le_rfl hsub).vertical hJ hj' hl (hl b.graph) h₃ h'
  exact (mul_le_mul hl₀ hh (Nat.cast_nonneg _) hl₁).trans
    ((le_add_of_nonneg_left (mul_nonneg h₀.2.1 hu)).trans (le_add_of_nonneg_right hs))
end Iris71.Geo.Flow
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C : Ideal R} {F Q : R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h x y : ℕ} {m n g η k u l a w : ℚ}
local notation "U" => axisU
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem LawBudget.charge72 (b : LawBudget C F Q m n) (hz : On G s C Γ) (pk : Packet72 G s t h)
    (ht : Tuning72 P h) (hΓ : Γ ⊆ t) (hr : Clear C G s Γ) (hc : 2*max (59900+(P.L₀:ℚ)) ((510+P.L₀)/θ) ≤ P.L₂)
    (hg : Plane.fee θ m n ≤ g) (hx : planeX F ≤ x) (hy : planeY F ≤ y)
    (q : Fare72 P m n g x y k u l) (ha : (planeA F:ℚ) ≤ a) (hw : 0 ≤ w) :
    reciprocal k * Γ.card ≤ row x y a k u l w (area C) := by
  have h₀ := q.prices b.order ((b.lower.trans b.value).trans ((Dual.slope.le_fee b.order).trans hg))
  apply (b.sum72 hz pk ht hΓ hr hc hg hx hy q).trans
  apply add_le_add
  · exact add_le_add
      (mul_le_mul_of_nonneg_left (b.cut.upper b.prime b.size.le ha (Nat.cast_le.mpr hy)) h₀.2.1)
      (mul_le_mul_of_nonneg_left (b.cut.second b.size.le ha (Nat.cast_le.mpr hx))
        (le_trans (by norm_num) h₀.2.2))
  exact mul_le_mul_of_nonneg_left ((b.cut.seed b.prime b.size b.seed
    (Nat.cast_le.mpr hx) (Nat.cast_le.mpr hy)).trans (le_add_of_nonneg_right
      (mul_nonneg hw (positive2 b.size.le (frame_good ..) S_good)))) (reciprocal_nn k)
end Iris71.Geo.Flow
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ : Ideal R} {F : R} {d : ℕ} {P : Phase} {z : Entry} {Γ : Finset K}
variable {k u l v : ℚ}
def curveRate72 (m : ℚ) : ℚ := 274396*m
structure Trial72 (P : Phase) (z : Entry) (Z₀ : Ideal R) (F : R) (d : ℕ) (Γ : Finset K) : Prop where
  parent : Parent Z₀ false
  view : dim (planeIdeal Z₀) = 3
  law : PlaneLaw Z₀ F d
  total : 1 ≤ planeX F
  active : 1 ≤ planeB F
  size : degreeG Z₀ = z.G
  left : degreeI Z₀ = z.I
  right : degreeJ Z₀ = z.R
  cap : z.R ≤ 300000
  usable : z.N = 0 ∨ z.N*Census.scale + curveLoss z.G ≤ Γ.card
  paid : ∀ k u l : ℚ, Fare72 P (depthM Z₀) (depthN Z₀) z.G (planeX F) (planeY F) k u l →
    reciprocal k*Γ.card ≤
      row (planeX F) (planeY F) (planeHeight F) k u l (curveRate72 (depthM Z₀)) (graphArea Z₀)
theorem Trial72.factor (q : Trial72 P z Z₀ F d Γ) :
    Link.jet θ (indexS Z₀) (indexX Z₀) ≤ inflate*Census.p*z.I := by
  have hh := graph_price q.parent.size
  rw [q.left,q.right] at hh
  have hi := q.law.lowerI q.parent.prime q.parent.size q.view
  rw [q.left] at hi
  have hb : (1:ℚ) ≤ (d:ℚ)*planeB F := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast q.law.pos) (by exact_mod_cast q.active)
  apply hh.trans
  norm_num [p7000,θ,inflate,Census.p] at hi ⊢
  linarith only [q.cap,hi,hb]
end Iris71.Geo.Flow
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ : Ideal R} {F : R} {d : ℕ} {P : Phase} {z : Entry} {Γ : Finset K}
variable {k u l v : ℚ}
theorem Trial72.loss (q : Trial72 P z Z₀ F d Γ) :
    extra (planeX F) (planeY F) (depthM Z₀) (depthN Z₀)
      (curveRate72 (depthM Z₀)) ≤ curveLoss z.G := by
  have hx := depth_width q.parent.size q.law
  have hy := depth_height q.law
  have ho := depth_order q.parent.size
  have hm := (show (1:ℚ) ≤ planeX F by exact_mod_cast q.total).trans hx
  have hm' := le_trans (by norm_num : (0:ℚ) ≤ 1) hm
  apply (extra_bound ho hx (hy.trans ho) ((Nat.cast_nonneg _).trans hy)).trans
  have hh := pow_le_pow_left₀ hm' (depth_global q.law q.parent.size q.size.le) 2
  unfold curveRate72 curveLoss
  linarith only [hh,mul_le_mul_of_nonneg_left hm hm',hm']
theorem Trial72.bill (q : Trial72 P z Z₀ F d Γ)
    (hf : Fare72 P (depthM Z₀) (depthN Z₀) z.G (planeX F) (planeY F) k u l) (hv : 0 ≤ v)
    (hr : u*((planeY F+1/2:ℚ)*indexX Z₀)+l*(indexS Z₀+planeX F*indexX Z₀) ≤
      v*Link.jet θ (indexS Z₀) (indexX Z₀)) :
    reciprocal k*z.N*Census.scale ≤ inflate*Census.p*z.I*v := by
  have ho := depth_order q.parent.size
  have hg := (graph_fee q.parent.size).trans q.size
  have hn := (Nat.cast_nonneg _).trans (depth_height q.law)
  have h₀ := hf.prices ho (hn.trans ((Dual.slope.le_fee ho).trans hg.le))
  have hh := (q.paid k u l hf).trans (row_plane q.law q.parent.prime q.parent.size
    q.parent.seeds q.view q.total h₀.2.1 (by linarith only [h₀.2.2]))
  have hi := (graph_index q.parent.size).jet_nn Dual.slope
  have ht := mul_le_mul_of_nonneg_left q.factor hv
  rcases q.usable with he|he
  · rw [he,mul_zero,zero_mul]
    exact mul_nonneg (hi.trans q.factor) hv
  linarith only [hr,ht,hh,mul_le_mul_of_nonneg_left (add_le_add_right q.loss
    (z.N*Census.scale) |>.trans he) (reciprocal_nn k)]
theorem Trial72.bill_low (q : Trial72 P z Z₀ F d Γ)
    (hy : planeY F = 1) (hf : Fare72 P (depthM Z₀) (depthN Z₀) z.G (planeX F) (planeY F) k u l) (hv : 0 ≤ v)
    (hr : u*(indexX Z₀+graphArea Z₀ (frame 1 1) (frame 1 1))+l*(indexS Z₀+planeX F*indexX Z₀) ≤
      v*Link.jet θ (indexS Z₀) (indexX Z₀)) :
    reciprocal k*z.N*Census.scale ≤ inflate*Census.p*z.I*v := by
  have ho := depth_order q.parent.size
  have hg := (graph_fee q.parent.size).trans q.size
  have hn := (Nat.cast_nonneg _).trans (depth_height q.law)
  have h₀ := hf.prices ho (hn.trans ((Dual.slope.le_fee ho).trans hg.le))
  have hh := (q.paid k u l hf).trans (row_plane_low q.law q.parent.prime q.parent.size
    q.parent.seeds q.view q.total hy h₀.2.1 (by linarith only [h₀.2.2]))
  have hi := (graph_index q.parent.size).jet_nn Dual.slope
  have ht := mul_le_mul_of_nonneg_left q.factor hv
  rcases q.usable with he|he
  · rw [he,mul_zero,zero_mul]
    exact mul_nonneg (hi.trans q.factor) hv
  linarith only [hr,ht,hh,mul_le_mul_of_nonneg_left (add_le_add_right q.loss
    (z.N*Census.scale) |>.trans he) (reciprocal_nn k)]
end Iris71.Geo.Flow
end
end

section
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Module Submodule Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Iris71.Dual Iris71.Height
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
variable {Z₀ : Ideal R} {F : R} {d : ℕ} {P : Phase} {z : Entry} {Γ : Finset K}

private theorem plane_compare (hd : dim Z₀ = 3) {A : System} (ha : Good A) :
    mixed Z₀ [B₁,B₁,A] ≤ mixed Z₀ [B₁,B₂,A] ∧
    2*mixed Z₀ [B₁,B₂,A] ≤ mixed Z₀ [B₂,B₂,A] := by
  have h := jet_index ((proper1 ha).cons (frame_good 1 1)) hd.le
  rw [three_swap hd (frame_good 2 2) (frame_good 1 1) ha] at h
  have h₀ := mixed_nonneg (((proper1 ha).cons (frame_good 1 1)).cons (frame_good 1 1)) hd.le
  exact ⟨by linarith only [h,h₀],jet_index ((proper1 ha).cons (frame_good 2 2)) hd.le⟩

theorem motion_S (hp : Parent Z₀ false) (hu : 0 < mixed Z₀ [B₁,S,T]) :
    mixed Z₀ [B₁,B₁,S]*(mixed Z₀ [B₂,S,T]+mixed Z₀ [B₁,S,T]) ≤
      mixed Z₀ [B₂,B₂,S]*mixed Z₀ [B₁,S,T] := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  let j := generic slotsS Ω
  let e := liftSystem (Generic 1) j
  have hs := seed_first hp.seeds
  have h := independent_slotsS hp.prime hs
  have h₀ := generic_dimension slotsS hp.prime h
  rw [hp.size,Fintype.card_fin] at h₀
  have h₁ : dim (Z₀.map j) = 2 := by unfold j;omega
  have h₂ := _root_.Atlas71.Multi.motion_reverse_pair (generic_prime slotsS hp.prime h).1 h₁
    ((frame_good 1 1).change_system (Generic 1) j)
    ((frame_good 2 2).change_system (Generic 1) j) (T_good.change_system (Generic 1) j)
  have he {A B : System} (ha : Good A) (hb : Good B) :
      mixed (Z₀.map j) [e A,e B] = mixed Z₀ [A,B,S] :=
    (mixed_slotsS hp.prime hs ((proper1 hb).cons ha) hp.size.le).symm.trans
      (rotate3 hp.size.le S_good ha hb)
  have ht {A : System} (ha : Good A) :
      mixed (Z₀.map j) [e A,e T] = mixed Z₀ [A,S,T] :=
    (he ha T_good).trans (mixed_perm (((proper1 S_good).cons T_good).cons ha)
      hp.size.le ((List.Perm.swap _ _ []).cons _))
  rw [ht (frame_good 1 1),ht (frame_good 2 2),
    he (frame_good 1 1) (frame_good 1 1),he (frame_good 1 1) (frame_good 2 2),
    he (frame_good 2 2) (frame_good 2 2)] at h₂
  exact h₂ hu (plane_compare hp.size S_good).1 (plane_compare hp.size S_good).2

theorem motion_T (hp : Parent Z₀ false) (hu : 0 < mixed Z₀ [B₁,S,T]) :
    mixed Z₀ [B₁,B₁,T]*(mixed Z₀ [B₂,S,T]+mixed Z₀ [B₁,S,T]) ≤
      mixed Z₀ [B₂,B₂,T]*mixed Z₀ [B₁,S,T] := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  let j := generic slotsT Ω
  let e := liftSystem (Generic 1) j
  have hs := seed_other hp.seeds
  have h := independent_slotsT hp.prime hs
  have h₀ := generic_dimension slotsT hp.prime h
  rw [hp.size,Fintype.card_fin] at h₀
  have h₁ : dim (Z₀.map j) = 2 := by unfold j;omega
  have h₂ := _root_.Atlas71.Multi.motion_reverse_pair (generic_prime slotsT hp.prime h).1 h₁
    ((frame_good 1 1).change_system (Generic 1) j)
    ((frame_good 2 2).change_system (Generic 1) j) (S_good.change_system (Generic 1) j)
  have he {A B : System} (ha : Good A) (hb : Good B) :
      mixed (Z₀.map j) [e A,e B] = mixed Z₀ [A,B,T] :=
    (mixed_slotsT hp.prime hs ((proper1 hb).cons ha) hp.size.le).symm.trans
      (rotate3 hp.size.le T_good ha hb)
  rw [he (frame_good 1 1) S_good,he (frame_good 2 2) S_good,
    he (frame_good 1 1) (frame_good 1 1),he (frame_good 1 1) (frame_good 2 2),
    he (frame_good 2 2) (frame_good 2 2)] at h₂
  exact h₂ hu (plane_compare hp.size T_good).1 (plane_compare hp.size T_good).2

private theorem motion_pair_total {a b c d u v m p : ℚ} (hp : 0 ≤ p)
    (h₁ : a*(u+v) ≤ c*v) (h₂ : b*(u+v) ≤ d*v) :
    (p*a+b)*(2*(u/2)+v) ≤ (2*((p*c+d-m)/2)+m)*v := by
  calc
    _ = p*(a*(u+v))+b*(u+v) := by ring
    _ ≤ p*(c*v)+d*v := add_le_add (mul_le_mul_of_nonneg_left h₁ hp) h₂
    _ = _ := by ring

theorem Trial72.motion (q : Trial72 P z Z₀ F d Γ) (hy : planeY F = 1) :
    0 ≤ graphArea Z₀ B₁ B₁ ∧
    2*graphArea Z₀ B₁ B₁ ≤ indexX Z₀ ∧
    graphArea Z₀ B₁ B₁*(2*depthM Z₀+depthN Z₀*planeX F) ≤
      (2*indexS Z₀+indexX Z₀)*(depthN Z₀*planeX F) ∧
    0 < depthN Z₀ ∧ depthN Z₀*planeX F ≤ depthM Z₀ := by
  have h : depthN Z₀ = (d:ℚ) := by rw [depth_value q.law,hy,Nat.cast_one,mul_one]
  rw [h]
  have hn : 0 < (d:ℚ) := by exact_mod_cast q.law.pos
  refine ⟨graph_nn q.parent.size (frame_good _ _) (frame_good _ _),
    graph_width q.parent.prime q.parent.size q.view,?_,hn,depth_total q.parent.size q.law⟩
  have hu : 0 < mixed Z₀ [B₁,S,T] := by
    rw [q.law.total]
    exact mul_pos hn (by exact_mod_cast q.total)
  have h₁ := motion_S q.parent hu
  have h₂ := motion_T q.parent hu
  rw [← q.law.total]
  unfold indexS graphArea depthM
  exact motion_pair_total (m:=indexX Z₀) (Nat.cast_nonneg (α:=ℚ) p7000) h₁ h₂
end Iris71.Geo.Flow
end
end

section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ C : Ideal R} {F : R} {d : ℕ} {P : Phase} {z : Entry} {Γ : Finset K}
theorem Trial72.proper (q : Trial72 P z Z₀ F d Γ) (h : 1 ≤ planeY F ∨ 2 ≤ planeX F) :
    ProperBill P z := by
  have hm := depth_width q.parent.size q.law
  have hn := depth_height q.law
  have hg := (graph_fee q.parent.size).trans q.size
  have hi := graph_index q.parent.size
  by_cases hy : 1 ≤ planeY F
  · have hv : 1 ≤ depthN Z₀ := le_trans (by exact_mod_cast hy) hn
    obtain ⟨M,hM⟩ := depth_nat q.parent.size
    obtain ⟨N,hN⟩ := depth_nat' q.law
    exact q.bill (.high hv M N hM hN) (Link.high_pos Dual.slope _).le
      (high_direct hi hm hn (depth_order q.parent.size) hv hg.le)
  have hx := h.resolve_left hy
  have hy' : planeY F = 0 := by omega
  have he : depthN Z₀ = 0 := by rw [depth_value q.law,hy',Nat.cast_zero,mul_zero]
  have hv : 2 ≤ depthM Z₀ := le_trans (by exact_mod_cast hx) hm
  rw [he] at hg hn
  exact q.bill (.scalar he hv) (Link.high_pos Dual.slope _).le (scalar_direct hi hm hn hv hg.le)
section
variable {x m n g D : ℚ}
open Plane Link

theorem low_shape {Q b w xBound A v : ℚ}
    (hi : Index b Q) (hw : 0 ≤ w) (hw' : 2*w ≤ Q)
    (hm : w*(2*m+n*x) ≤ (2*b+Q)*(n*x)) (hn : 0 ≤ n)
    (hx : x ≤ xBound) (hX : xBound ≤ 6) (hd : 7 ≤ D) (hA : 10 ≤ A)
    (hr : 3*D/2 ≤ A ∨
      (0 ≤ v ∧ v*(2*m+n*xBound) ≤ D ∧ 3*D/2+v*(3*n*xBound/2-m) ≤ A ∧ 2*v*n*xBound ≤ 183/1000*A)) :
    (D-1)*(Q+w)+(1/8)*(b+x*Q) ≤ (A/a θ) * Link.jet θ b Q := by
  have hnn : 0 ≤ A := by linarith only [hA]
  have h₁ : D*(Q+w) ≤ A*Q+183/1000*A*(b-Q/2) := by
    rcases hr with ht|⟨hv,hD,hu,hr⟩
    · linarith only [mul_le_mul_of_nonneg_left hw' (show 0 ≤ D by linarith only [hd]),
        mul_le_mul_of_nonneg_right ht hi.pos,mul_nonneg hnn hi.base]
    have h₂ : w*(2*m+n*xBound) ≤ (2*b+Q)*(n*xBound) := by
      linarith only [hm,mul_nonneg (show 0 ≤ 2*b+Q-w by linarith only [hi.cap,hi.pos,hw'])
        (mul_nonneg hn (sub_nonneg.mpr hx))]
    have h₃ := mul_le_mul_of_nonneg_left h₂ hv
    have h₄ := mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr hw')
    linarith only [h₃,h₄,mul_le_mul_of_nonneg_right hu hi.pos,mul_le_mul_of_nonneg_right hr hi.base]
  have h₂ : (1/8+183/1000*A)/c θ ≤ A/a θ := by
    norm_num [θ,a,c];linarith only [hA]
  apply le_trans _ (hi.factor Dual.slope h₂ (le_refl _))
  linarith only [h₁,hw,hi.pos,mul_le_mul_of_nonneg_right (hx.trans hX) hi.pos]

theorem low_shape_4 {Q b w : ℚ}
    (hi : Index b Q) (hw : 0 ≤ w) (hw' : 2*w ≤ Q)
    (hm : w*(2*m+n*x) ≤ (2*b+Q)*(n*x)) (hn : 0 < n) (hm' : 0 ≤ m)
    (hx : x ≤ 4) (hg : Plane.fee θ m n ≤ g) :
    ∃ D : ℚ, 7 ≤ D ∧ D ≤ lowDegree g ∧ 2*m+max 0 (x-2)*n ≤ D ∧
      (D-1)*(Q+w)+(1/8)*(b+x*Q) ≤ ((1304/1000*lowDegree g)/a θ) * Link.jet θ b Q := by
  have h₀ : 10 ≤ lowDegree g := le_max_left _ _
  have h₁ : val 610000000*g ≤ lowDegree g := le_max_right _ _
  norm_num [Plane.fee,θ,val,Certificate.rat,unit] at hg h₁
  let D : ℚ := max 7 (2*m+2*n)
  have hd : 7 ≤ D := le_max_left _ _
  refine ⟨D,hd,max_le (by linarith only [h₀]) (by linarith only [hg,h₁,hn,hm']),?_,?_⟩
  · have h₂ : max 0 (x-2) ≤ (2:ℚ) := max_le (by norm_num) (by linarith only [hx])
    exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right h₂ hn.le)).trans (le_max_right _ _)
  apply low_shape (v:=390/1000) hi hw hw' hm hn.le hx (by norm_num) hd (by linarith only [h₀])
  by_cases he : 3*D/2 ≤ 1304/1000*lowDegree g
  · exact Or.inl he
  right
  have he' : 7 ≤ 2*m+2*n := by
    by_contra! ha
    rw [show D = 7 from max_eq_left ha.le] at he
    linarith only [he,h₀]
  rw [show D = 2*m+2*n from max_eq_right he'] at he ⊢
  exact ⟨by norm_num,by linarith only [he,hg,h₁,hn,hm'],
    by linarith only [he,hg,h₁,hn,hm'],by linarith only [he,hg,h₁,hn,hm']⟩

theorem low_shape_5 {Q b w : ℚ}
    (hi : Index b Q) (hw : 0 ≤ w) (hw' : 2*w ≤ Q)
    (hm : w*(2*m+n*x) ≤ (2*b+Q)*(n*x)) (hn : 0 < n) (hm' : 0 ≤ m)
    (hx : x ≤ 5) (hg : Plane.fee θ m n ≤ g) :
    ∃ D : ℚ, 7 ≤ D ∧ D ≤ lowDegree g ∧ 2*m+max 0 (x-2)*n ≤ D ∧
      (D-1)*(Q+w)+(1/8)*(b+x*Q) ≤ ((1413/1000*lowDegree g)/a θ) * Link.jet θ b Q := by
  have h₀ : 10 ≤ lowDegree g := le_max_left _ _
  have h₁ : val 610000000*g ≤ lowDegree g := le_max_right _ _
  norm_num [Plane.fee,θ,val,Certificate.rat,unit] at hg h₁
  let D : ℚ := max 7 (2*m+3*n)
  have hd : 7 ≤ D := le_max_left _ _
  refine ⟨D,hd,max_le (by linarith only [h₀]) (by linarith only [hg,h₁,hn,hm']),?_,?_⟩
  · have h₂ : max 0 (x-2) ≤ (3:ℚ) := max_le (by norm_num) (by linarith only [hx])
    exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right h₂ hn.le)).trans (le_max_right _ _)
  apply low_shape (v:=171/1000) hi hw hw' hm hn.le hx (by norm_num) hd (by linarith only [h₀])
  by_cases he : 3*D/2 ≤ 1413/1000*lowDegree g
  · exact Or.inl he
  right
  have he' : 7 ≤ 2*m+3*n := by
    by_contra! ha
    rw [show D = 7 from max_eq_left ha.le] at he
    linarith only [he,h₀]
  rw [show D = 2*m+3*n from max_eq_right he'] at he ⊢
  exact ⟨by norm_num,by linarith only [he,hg,h₁,hn,hm'],
    by linarith only [he,hg,h₁,hn,hm'],by linarith only [he,hg,h₁,hn,hm']⟩

end
theorem Trial72.cut_4 (q : Trial72 P z Z₀ F d Γ) (hx : planeX F ≤ 4) (hy : planeY F = 1) :
    reciprocal (P.L₀*lowDegree z.G)*z.N*Census.scale ≤
      inflate*Census.p*z.I*((1304/1000*lowDegree z.G)/Plane.a θ) := by
  obtain ⟨hw,hw',hm,hn,hm'⟩ := q.motion hy
  have hv := (mul_nonneg hn.le (Nat.cast_nonneg _)).trans hm'
  have hg := (graph_fee q.parent.size).trans q.size
  obtain ⟨D,hD,hd,hf,hr⟩ := low_shape_4 (graph_index q.parent.size) hw hw' hm hn hv
    (by exact_mod_cast hx) hg.le
  have hp := (lowDegree_pos z.G).le
  exact q.bill_low hy (.cut (by omega) hy.le hD hd hf) (div_nonneg (by positivity) Dual.slope.ap.le) hr
theorem Trial72.cut_5 (q : Trial72 P z Z₀ F d Γ) (hx : planeX F ≤ 5) (hy : planeY F = 1) :
    reciprocal (P.L₀*lowDegree z.G)*z.N*Census.scale ≤
      inflate*Census.p*z.I*((1413/1000*lowDegree z.G)/Plane.a θ) := by
  obtain ⟨hw,hw',hm,hn,hm'⟩ := q.motion hy
  have hv := (mul_nonneg hn.le (Nat.cast_nonneg _)).trans hm'
  have hg := (graph_fee q.parent.size).trans q.size
  obtain ⟨D,hD,hd,hf,hr⟩ := low_shape_5 (graph_index q.parent.size) hw hw' hm hn hv
    (by exact_mod_cast hx) hg.le
  have hp := (lowDegree_pos z.G).le
  exact q.bill_low hy (.cut (by omega) hy.le hD hd hf) (div_nonneg (by positivity) Dual.slope.ap.le) hr
theorem Trial72.low (q : Trial72 P z Z₀ F d Γ) (hx : planeX F ≤ 6) (hy : planeY F ≤ 1) :
    LowBill P z := by
  have hD : 10 ≤ lowDegree z.G := le_max_left _ _
  have hp : 0 ≤ lowDegree z.G := le_trans (by norm_num) hD
  exact q.bill (.low hx hy) (div_nonneg (by positivity) Dual.slope.ap.le)
    (low_direct (graph_index q.parent.size) (by exact_mod_cast hx) (by exact_mod_cast hy) hD)
end Iris71.Geo.Flow
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C Z₀ J : Ideal R} {P : Phase} {s : K}
variable {G : Decoders} {Γ t : Finset K} {h : ℕ} {m n : ℚ}
local notation "v" => MvPolynomial.X
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem static_paid72 {h₀ : ℕ} (hb : SpanBudget C m n) (h : Parent Z₀ false) (hf : PairFull Z₀)
    (hl : Z₀ ≤ C) (hi : ¬ PairFull C) (hz : On G s C Γ) (hr : Clear C G s Γ)
    (pk : Packet72 G s t h₀) (ht : Tuning72 P h₀) (hΓ : Γ ⊆ t) (hm : m ≤ 20000) :
    (Γ.card:ℚ) ≤ curveRate72 m * mixed C [B₂,S] := by
  have hs := positive2 hb.size.le (frame_good 2 2) S_good
  have hm₀ := (hb.lower.trans hb.value).trans hb.order
  rcases Γ.eq_empty_or_nonempty with he|he
  · rw [he,Finset.card_empty,Nat.cast_zero,curveRate72];positivity
  obtain ⟨f,hn,he',hw⟩ := static_width hb h hf hl hi hz hr he
  have h₁ := hw.trans hb.jet
  have h₂ : 2*(planeX (fromPair f):ℚ) ≤ mixed C [B₂,S] :=
    (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℚ) ≤ 2)).trans
      (jet_index (proper1 S_good) hb.size.le)
  have hd : planeX (fromPair f) < p7000 := by
    exact_mod_cast ((h₁.trans hm).trans_lt (show (20000:ℚ) < p7000 by norm_num [p7000]))
  apply (static_plane_count72 pk ⟨ht.low,ht.high⟩ hΓ hn (pair_excludes f 2 le_rfl)
    ⟨pair_excludes f 3 (by decide),pair_excludes f 4 (by decide)⟩ hd
    (fun z h' => hz z h' _ he')).trans
  unfold curveRate72
  linarith only [mul_le_mul h₁ h₂ (by positivity) hm₀,sq_nonneg (planeX (fromPair f):ℚ)]
end Iris71.Geo.Flow
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C Z₀ J : Ideal R} {P : Phase} {s : K} {F : R}
variable {G : Decoders} {Γ t : Finset K} {h d : ℕ} {k u l g η : ℚ}
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem graph_paid72 (q : PlaneLaw Z₀ F d) (hp : Parent Z₀ false) (hv : dim (planeIdeal Z₀) = 3)
    (hx : 1 ≤ planeX F) (ha : planeA F < p7000) (hb : 1 ≤ planeB F)
    (hg : degreeG Z₀ = g) (h₁ : g ≤ 3400) (hj : degreeJ Z₀ ≤ 300000)
    (h₂ : (planeX F:ℚ)*degreeJ Z₀ ≤ 570000000) (hp' : ParentProbe Z₀ F)
    (pk : Packet72 G s t h) (ht : Tuning72 P h) (hc : 2*max (59900+(P.L₀:ℚ)) ((510+P.L₀)/θ) ≤ P.L₂) (hΓ : Γ ⊆ t)
    (hz : On G s Z₀ Γ) (hr : Clear Z₀ G s Γ)
    (hf : Fare72 P (depthM Z₀) (depthN Z₀) g (planeX F) (planeY F) k u l) :
    reciprocal k*Γ.card ≤
      row (planeX F) (planeY F) (planeHeight F) k u l (curveRate72 (depthM Z₀)) (graphArea Z₀) := by
  obtain ⟨L,hL⟩ := proper_cut hp.prime (graph_proper hp.seeds) (show dim Z₀ = 2+1 from hp.size)
  have hfee := ((graph_fee hp.size).trans hg).le
  have hd := depth_order hp.size
  have h₀ := (Nat.cast_nonneg _).trans (depth_height q)
  have hpos := hf.prices hd (h₀.trans ((Dual.slope.le_fee hd).trans hfee))
  have hpos' := (reciprocal_eighth k).trans hpos.2.2
  have hpos'' := (reciprocal_nn k).trans hpos'
  have hw : 0 ≤ curveRate72 (depthM Z₀) := mul_nonneg (by norm_num) (h₀.trans hd)
  have hm := (depth_global q hp.size (hg.le.trans h₁)).trans (show (3400:ℚ)/θ ≤ 20000 by norm_num [θ])
  have hx' : (1:ℚ) ≤ planeX F := by exact_mod_cast hx
  have ha' : 0 ≤ planeHeight F := by unfold planeHeight;positivity
  apply graph_charge hL hp.prime hp.size hp.seeds hz hx' (Nat.cast_nonneg _) ha'
    hpos.2.1 hpos'' hw
  intro C hC Γ' hsub h'
  obtain ⟨hc',hl,he,hs⟩ := hL.has C hC
  have hvac := row_vacant (k:=k) (y:=planeY F) hs.le hx' (Nat.cast_nonneg _) ha'
    hpos.2.1 hpos'' hw
  by_cases hs' : Nonconstant C 3
  · have hb' := graph_span hL hp.prime hp.size hp.seeds hC hs'
      (le_refl _) (show mixed Z₀ [B₂,S,T] ≤ 2*depthM Z₀ by unfold depthM;linarith) hd
    have hr' := hr.weaken hl hsub
    by_cases hi : PairFull C
    · have hu := regular_choice q hp hv hj h₂ hc' hs hs' hl hi he hp'
      obtain ⟨H,Q,b,hX,hY,hA⟩ := law_choice q hp hl hb' (hg.le.trans h₁) ha hi hu
      exact b.charge72 h' pk ht (hsub.trans hΓ) hr' hc hfee hX hY hf hA hw
    have hu := static_paid72 hb' hp (moving_full q hb) hl hi h' hr' pk ht (hsub.trans hΓ) hm
    exact ((mul_le_mul_of_nonneg_left hu (reciprocal_nn k)).trans
      (le_add_of_nonneg_left (mul_nonneg hpos'' (positive2 hs.le (frame_good ..) (frame_good ..))))).trans hvac
  have hu := graph_vertical hp (moving_full q hb) hc' hs hl he hs' h'
  exact ((mul_le_mul hpos' hu (Nat.cast_nonneg _) hpos'').trans
    (le_add_of_nonneg_right (mul_nonneg (reciprocal_nn k)
      (mul_nonneg hw (positive2 hs.le (frame_good ..) S_good))))).trans hvac
end Iris71.Geo.Flow
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {Z₀ J J' : Ideal R} {f : JetRing} {a b : ℕ}
variable {G : Decoders} {s x y : K} {Γ t : Finset K} {h : ℕ} {P : Phase}
local notation "std" => standard (Fin 3) Ω
local notation "v" => MvPolynomial.X
theorem ridge_single72 (pk : Packet72 G s t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t)
    (Z₀ : Ideal R) (W : Ideal JetRing) : (ridgeOn Z₀ G s Γ W).card ≤ 1 := by
  obtain ⟨r,B,V,F,a,hp,_⟩ := pk.input ht.low ht.high
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx₀,J,q,hx₁,hx₂⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy₀,J',_,hy₁,hy₂⟩ := Finset.mem_filter.mp hy
  have hh := q.common hx₁ hy₁ (hx₂.trans hy₂.symm)
  exact Quartz72.Curve.decoder_inj hp Quartz72.Curve.value (hΓ hx₀) (hΓ hy₀)
    ((algebraMap BaseField Ω).injective hh)
theorem ridge_bound72 (hp : Parent Z₀ false) (hf : JetLaw Z₀ f b a)
    (hw : 0 < degreeOf 2 f) (hd : f.totalDegree < p7000)
    (pk : Packet72 G s t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t) :
    ((ridgeSamples Z₀ G s Γ).card:ℚ) ≤ (f.totalDegree:ℚ)^2 := by
  obtain ⟨hn,hm⟩ := static_partial hf hw hd
  have hd₀ : dim (jetIdeal Z₀) = 1+1 := hp.jets
  obtain ⟨L,hL⟩ := proper_cut (hp.prime.comap fromJet) hn hd₀
  apply le_trans _ (static_lines hp hf hL hm)
  rw [← one_mul ((ridgeSamples Z₀ G s Γ).card:ℚ)]
  apply list_count (f:=ridgeOn Z₀ G s Γ) _ zero_le_one
  · intro W hW
    obtain ⟨hw,_,_,hd'⟩ := hL.has W hW
    rw [one_mul]
    exact le_trans (by exact_mod_cast ridge_single72 pk ht hΓ Z₀ W) (jet_line_pos hw hd')
  intro z hz
  obtain ⟨hz',J,q,hj⟩ := Finset.mem_filter.mp hz
  have hi := (fixed_dimension q.prime q.graph q.seed).trans q.dim_one
  exact ⟨jetIdeal J,hL.full _ (q.prime.comap fromJet) (fun _ h => q.parent h)
    (q.cut hf) hi,Finset.mem_filter.mpr ⟨hz',J,q,hj,rfl⟩⟩
theorem clear_samples72 (hp : Parent Z₀ false) (hf : JetLaw Z₀ f b a)
    (hw : 0 < degreeOf 2 f) (hi : 0 < degreeI Z₀) (hu : degreeI Z₀ ≤ 19000)
    (pk : Packet72 G s t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t) :
    ∃ Γ' ⊆ Γ, Clear Z₀ G s Γ' ∧
      (Γ.card:ℚ) ≤ (Γ':Finset K).card + (degreeI Z₀ / Link.c θ)^2 := by
  have hj := jet_size hf hi
  have hd : f.totalDegree < p7000 := by
    have he := hj.trans (div_le_div_of_nonneg_right hu (Link.c_pos Dual.slope).le)
    exact_mod_cast he.trans_lt (show (19000:ℚ)/Link.c θ < p7000 by norm_num [Link.c,θ,p7000])
  have hh := (ridge_bound72 hp hf hw hd pk ht hΓ).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2)
  refine ⟨_,Finset.sdiff_subset,clear_rest Z₀ G s Γ,?_⟩
  have ha : ridgeSamples Z₀ G s Γ ⊆ Γ := Finset.filter_subset _ _
  have he := congrArg (Nat.cast (R:=ℚ)) (Finset.card_sdiff_add_card_eq_card ha)
  rw [Nat.cast_add] at he
  exact he.symm.le.trans (add_le_add (le_refl _) hh)
end Iris71.Geo.Flow
end
end
section
set_option maxHeartbeats 3300000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual Iris71.Geo Iris71.Census Iris71.Link Iris71.Plane
open Koala73.Geometry
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical

def mapped72 (r : Entry) : Entry :=
  {r with H := r.G/2 + Lines.B*(r.H-r.G/2)/B, J := r.G/2 + Lines.A*(r.J-r.G/2)/Dual.A}

theorem left72 (r : Entry) : (mapped72 r).I = 4*Lines.B*(r.H-r.G/2) := by
  norm_num [Entry.I,mapped72,Lines.B,B]
  <;> ring
theorem right72 (r : Entry) : (mapped72 r).R = 4*Lines.A*(r.J-r.G/2) := by
  norm_num [Entry.R,mapped72,Lines.A,Dual.A]
  <;> ring

structure Numbers72 (p : Tariff) : Prop where
  balance : 2*max (59900+(p.phase.L₀:ℚ)) ((510+p.phase.L₀)/θ) ≤ p.phase.L₂
  low : p.tax.low = 6823
  high : p.tax.high = 37301
  limit : p.phase.L₂ ≤ 276686
  tier : (p.phase.L₀ ≤ 11491 ∧ p.tax.g₁ = 215494) ∨ p.tax.g₁ = 217500
  second : p.tax.g₂ = 4368
  third : p.tax.g₃ = 358
  linear : p.tax.d₁ = 560653
  quiet : (p.phase.L₀ ≤ 11491 ∧ p.tax.d₂ = 149729) ∨ p.tax.d₂ = 150000
  weight : (p.phase.L:ℚ) ≤ p.phase.L₂ * Plane.a θ

variable {r : Entry} {p : Tariff} {x : ℚ}

theorem Numbers72.high_bound (b : Numbers72 p) (hn : 0 ≤ r.N) (hg : 0 ≤ r.G) (hf : r.G/2 ≤ r.H)
    (hh : ProperBill p.phase (mapped72 r)) (hx : r.G ≤ x) :
    r.G/2 + p.tax.highRate x*r.N ≤ r.H := by
  have h₀ := reciprocal_anti (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg p.tax.L₂))
  unfold ProperBill at hh
  rw [left72] at hh
  have hi := mul_nonneg (show 0 ≤ 4*Lines.B by norm_num [Lines.B]) (sub_nonneg.mpr hf)
  have h₁ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hn)
    scale_pos.le).trans hh
  have h₂ := (high_pos Dual.slope _).trans_le (high_cost hg hx)
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left (high_cost hg hx)
    (mul_nonneg (mul_nonneg inflate_pos.le p_pos.le) hi))
  have h₄ : 37301*inflate*Census.p*(4*Lines.B) ≤ scale := by norm_num [inflate,Census.p,Lines.B,scale]
  rw [add_comm,← le_sub_iff_add_le,Tax.highRate,b.high,Nat.cast_ofNat,div_mul_eq_mul_div]
  apply (div_le_iff₀ h₂).mpr
  apply le_of_mul_le_mul_right _ scale_pos
  linarith only [h₃,mul_le_mul_of_nonneg_right h₄ (mul_nonneg (sub_nonneg.mpr hf) h₂.le)]

theorem Numbers72.low_bound_4 (b : Numbers72 p) (hn : 0 ≤ r.N) (hf : r.G/2 ≤ r.H)
    (hh : reciprocal (p.phase.L₀*lowDegree r.G)*r.N*Census.scale ≤
      inflate*Census.p*(mapped72 r).I*((1304/1000*lowDegree r.G)/a θ)) (hx : r.G ≤ x) :
    r.G/2 + p.tax.lowRate 11 x*r.N ≤ r.H := by
  have hd : lowDegree r.G ≤ lowDegree x :=
    max_le_max le_rfl (mul_le_mul_of_nonneg_left hx (val_nn _))
  have h₀ := reciprocal_anti (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg p.tax.L₀))
  rw [left72] at hh
  have hi := mul_nonneg (show 0 ≤ 4*Lines.B by norm_num [Lines.B]) (sub_nonneg.mpr hf)
  have h₁ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hn)
    scale_pos.le).trans hh
  have hd' : (1304/1000*lowDegree r.G)/a θ ≤ (1304/1000*lowDegree x)/a θ := by
    apply div_le_div_of_nonneg_right _ Dual.slope.ap.le
    linarith only [hd]
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hd'
    (mul_nonneg (mul_nonneg inflate_pos.le p_pos.le) hi))
  have h₃ : 7848*inflate*Census.p*(4*Lines.B)*(1304/1000) ≤ scale*a θ := by
    norm_num [inflate,Census.p,Lines.B,a,θ,scale]
  have htax : p.tax.lowAt 11 = 7848 := by rw [Tax.lowAt,b.low];decide
  rw [add_comm,← le_sub_iff_add_le,Tax.lowRate,htax,Nat.cast_ofNat,div_mul_eq_mul_div]
  apply (div_le_iff₀ (lowDegree_pos _)).mpr
  apply le_of_mul_le_mul_right _ (mul_pos scale_pos Dual.slope.ap)
  rw [← mul_div_assoc] at h₂
  have h₄ := (le_div_iff₀ Dual.slope.ap).mp h₂
  linarith only [h₄,mul_le_mul_of_nonneg_right h₃
    (mul_nonneg (sub_nonneg.mpr hf) (lowDegree_pos x).le)]
theorem Numbers72.low_bound_5 (b : Numbers72 p) (hn : 0 ≤ r.N) (hf : r.G/2 ≤ r.H)
    (hh : reciprocal (p.phase.L₀*lowDegree r.G)*r.N*Census.scale ≤
      inflate*Census.p*(mapped72 r).I*((1413/1000*lowDegree r.G)/a θ)) (hx : r.G ≤ x) :
    r.G/2 + p.tax.lowRate 10 x*r.N ≤ r.H := by
  have hd : lowDegree r.G ≤ lowDegree x :=
    max_le_max le_rfl (mul_le_mul_of_nonneg_left hx (val_nn _))
  have h₀ := reciprocal_anti (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg p.tax.L₀))
  rw [left72] at hh
  have hi := mul_nonneg (show 0 ≤ 4*Lines.B by norm_num [Lines.B]) (sub_nonneg.mpr hf)
  have h₁ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ hn)
    scale_pos.le).trans hh
  have hd' : (1413/1000*lowDegree r.G)/a θ ≤ (1413/1000*lowDegree x)/a θ := by
    apply div_le_div_of_nonneg_right _ Dual.slope.ap.le
    linarith only [hd]
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hd'
    (mul_nonneg (mul_nonneg inflate_pos.le p_pos.le) hi))
  have h₃ : 7242*inflate*Census.p*(4*Lines.B)*(1413/1000) ≤ scale*a θ := by
    norm_num [inflate,Census.p,Lines.B,a,θ,scale]
  have htax : p.tax.lowAt 10 = 7242 := by rw [Tax.lowAt,b.low];decide
  rw [add_comm,← le_sub_iff_add_le,Tax.lowRate,htax,Nat.cast_ofNat,div_mul_eq_mul_div]
  apply (div_le_iff₀ (lowDegree_pos _)).mpr
  apply le_of_mul_le_mul_right _ (mul_pos scale_pos Dual.slope.ap)
  rw [← mul_div_assoc] at h₂
  have h₄ := (le_div_iff₀ Dual.slope.ap).mp h₂
  linarith only [h₄,mul_le_mul_of_nonneg_right h₃
    (mul_nonneg (sub_nonneg.mpr hf) (lowDegree_pos x).le)]
end Iris71.Certificate.Corridor.Auction
end
end
section
set_option maxHeartbeats 9600000
set_option maxRecDepth 43000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
theorem nextNumber {k : ℕ} {l : List Bin} {i : Bin}
    (h : Numbers72 (venue k i).sheet.law)
    (next : ∀ j ∈ l, Numbers72 (venue k j).sheet.law) :
    ∀ j ∈ i::l, Numbers72 (venue k j).sheet.law := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|u
  · exact h
  exact next j u
theorem costPair0 : 2*max (59900+((11026:ℕ):ℚ)) ((510+((11026:ℕ):ℚ))/θ) ≤ ((267738:ℕ):ℚ) := by norm_num [θ]
theorem weightPair0 : ((51301:ℕ):ℚ) ≤ ((267738:ℕ):ℚ)*Plane.a θ := by norm_num [Plane.a,θ]
theorem costPair1 : 2*max (59900+((11491:ℕ):ℚ)) ((510+((11491:ℕ):ℚ))/θ) ≤ ((268674:ℕ):ℚ) := by norm_num [θ]
theorem weightPair1 : ((51769:ℕ):ℚ) ≤ ((268674:ℕ):ℚ)*Plane.a θ := by norm_num [Plane.a,θ]
theorem costPair2 : 2*max (59900+((15423:ℕ):ℚ)) ((510+((15423:ℕ):ℚ))/θ) ≤ ((276686:ℕ):ℚ) := by norm_num [θ]
theorem weightPair2 : ((55775:ℕ):ℚ) ≤ ((276686:ℕ):ℚ)*Plane.a θ := by norm_num [Plane.a,θ]
theorem numbersBand0 : ∀ i ∈ Settlement.lane 0, Numbers72 (venue 0 i).sheet.law :=
  fun _ h => by simp [Settlement.lane] at h
theorem numbersBand1 : ∀ i ∈ Settlement.lane 1, Numbers72 (venue 1 i).sheet.law :=
  fun _ h => by simp [Settlement.lane] at h
theorem numbersBand2 : ∀ i ∈ Settlement.lane 2, Numbers72 (venue 2 i).sheet.law :=
  nextNumber (i:=b2_0) (show Numbers72 panel96.sheet.law from ⟨costPair0,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair0⟩) <|
  nextNumber (i:=b2_1) (show Numbers72 panel19.sheet.law from ⟨costPair0,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair0⟩) <|
  nextNumber (i:=b2_2) (show Numbers72 panel45.sheet.law from ⟨costPair0,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair0⟩) <|
  nextNumber (i:=b2_3) (show Numbers72 panel71.sheet.law from ⟨costPair0,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair0⟩) <|
  nextNumber (i:=b2_4) (show Numbers72 panel97.sheet.law from ⟨costPair0,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair0⟩) <|
  nextNumber (i:=b2_5) (show Numbers72 panel20.sheet.law from ⟨costPair0,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair0⟩) <|
  nextNumber (i:=b2_6) (show Numbers72 panel46.sheet.law from ⟨costPair0,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair0⟩) <|
  nextNumber (i:=b2_7) (show Numbers72 panel72.sheet.law from ⟨costPair0,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair0⟩) <|
  nextNumber (i:=b2_8) (show Numbers72 panel98.sheet.law from ⟨costPair0,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair0⟩) <|
  nextNumber (i:=b2_9) (show Numbers72 panel21.sheet.law from ⟨costPair0,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair0⟩) <|
  nextNumber (i:=b2_10) (show Numbers72 panel47.sheet.law from ⟨costPair0,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair0⟩) <|
  (by simp)
theorem numbersBand3 : ∀ i ∈ Settlement.lane 3, Numbers72 (venue 3 i).sheet.law :=
  nextNumber (i:=b3_0) (show Numbers72 panel73.sheet.law from ⟨costPair1,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair1⟩) <|
  nextNumber (i:=b3_1) (show Numbers72 panel99.sheet.law from ⟨costPair1,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair1⟩) <|
  nextNumber (i:=b3_2) (show Numbers72 panel22.sheet.law from ⟨costPair1,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair1⟩) <|
  nextNumber (i:=b3_3) (show Numbers72 panel48.sheet.law from ⟨costPair1,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair1⟩) <|
  nextNumber (i:=b3_4) (show Numbers72 panel74.sheet.law from ⟨costPair1,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair1⟩) <|
  nextNumber (i:=b3_5) (show Numbers72 panel100.sheet.law from ⟨costPair1,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair1⟩) <|
  nextNumber (i:=b3_6) (show Numbers72 panel23.sheet.law from ⟨costPair1,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair1⟩) <|
  nextNumber (i:=b3_7) (show Numbers72 panel49.sheet.law from ⟨costPair1,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair1⟩) <|
  nextNumber (i:=b3_8) (show Numbers72 panel75.sheet.law from ⟨costPair1,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair1⟩) <|
  nextNumber (i:=b3_9) (show Numbers72 panel101.sheet.law from ⟨costPair1,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair1⟩) <|
  nextNumber (i:=b3_10) (show Numbers72 panel24.sheet.law from ⟨costPair1,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair1⟩) <|
  nextNumber (i:=b3_11) (show Numbers72 panel50.sheet.law from ⟨costPair1,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair1⟩) <|
  nextNumber (i:=b3_12) (show Numbers72 panel76.sheet.law from ⟨costPair1,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair1⟩) <|
  (by simp)
theorem numbersBand4 : ∀ i ∈ Settlement.lane 4, Numbers72 (venue 4 i).sheet.law :=
  nextNumber (i:=b4_0) (show Numbers72 panel102.sheet.law from ⟨costPair2,rfl,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,by decide +kernel,weightPair2⟩) <|
  (by simp [Iris71.Certificate.Corridor.lane4])
theorem numbersAt {k : ℕ} (hk : k ≤ 4) {i : Bin} (hi : i ∈ Settlement.lane k) :
    Numbers72 (venue k i).sheet.law := by
  interval_cases k
  · exact numbersBand0 i hi
  · exact numbersBand1 i hi
  · exact numbersBand2 i hi
  · exact numbersBand3 i hi
  · exact numbersBand4 i hi
end Iris71.Certificate.Corridor.Auction
end
/- IrisDrowsyClear -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {Z₀ J J' : Ideal R} {f : JetRing} {a b : ℕ}
variable {G : Decoders} {s x y : K} {Γ t : Finset K} {h : ℕ} {P : Phase}
variable {d : ℕ} {F : R}
theorem drowsy_full (q : PlaneLaw Z₀ F d) (hb : 1 ≤ planeA F) : PairFull Z₀ := by
  apply bot_unique
  intro f hf
  rw [Ideal.mem_bot]
  by_contra hn
  have h₁ := (q.test (fromPair f) (pair_excludes f 2 le_rfl)).mp hf
  have h₂ := var_dvd 3 h₁ ((map_ne_zero_iff _ (rename_injective _ pair_inj)).mpr hn)
  rw [pair_excludes f 3 (by decide)] at h₂
  exact (not_le_of_gt hb) h₂
theorem jet_size_second (hf : JetLaw Z₀ f b a) (hi : 0 < degreeJ Z₀) :
    (f.totalDegree:ℚ) ≤ degreeJ Z₀ / Link.c θ := by
  have hp : 0 < a := by
    by_contra! hb
    rw [hf.degreeJ_eq,Nat.eq_zero_of_le_zero hb,Nat.cast_zero,zero_mul] at hi
    exact lt_irrefl _ hi
  apply (le_div_iff₀ (Link.c_pos Dual.slope)).mpr
  rw [mul_comm,hf.degreeJ_eq]
  exact (static_width_bound f).trans (le_mul_of_one_le_left (area_pos ..) (by exact_mod_cast hp))
theorem last_second (hf : JetLaw Z₀ f b a) (q : PlaneLaw Z₀ F d) (hb : 1 ≤ planeA F) :
    0 < degreeOf 2 f := by
  by_contra! h₀
  have hw : degreeOf 2 (fromJet f) = 0 := by
    change degreeOf (xSlot slots 2) (rename (xSlot slots) f) = 0
    rw [degreeOf_rename_of_injective jet_inj]
    exact Nat.eq_zero_of_le_zero h₀
  have hh := var_dvd 3 ((q.test _ hw).mp hf.mem) hf.prime.ne_zero
  rw [(fixed_jet f).1] at hh
  exact (not_le_of_gt hb) hh
theorem clear_second (hp : Parent Z₀ false) (hf : JetLaw Z₀ f b a)
    (hw : 0 < degreeOf 2 f) (hi : 0 < degreeJ Z₀) (hu : degreeJ Z₀ ≤ 247000)
    (pk : Packet72 G s t h) (ht : Tuning72 P h) (hΓ : Γ ⊆ t) :
    ∃ Γ' ⊆ Γ, Clear Z₀ G s Γ' ∧
      (Γ.card:ℚ) ≤ (Γ':Finset K).card + (degreeJ Z₀ / Link.c θ)^2 := by
  have hj := jet_size_second hf hi
  have hd : f.totalDegree < p7000 := by
    have he := hj.trans (div_le_div_of_nonneg_right hu (Link.c_pos Dual.slope).le)
    exact_mod_cast he.trans_lt (show (247000:ℚ)/Link.c θ < p7000 by norm_num [Link.c,θ,p7000])
  have hh := (ridge_bound72 hp hf hw hd pk ht hΓ).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2)
  refine ⟨_,Finset.sdiff_subset,clear_rest Z₀ G s Γ,?_⟩
  have ha : ridgeSamples Z₀ G s Γ ⊆ Γ := Finset.filter_subset _ _
  have he := congrArg (Nat.cast (R:=ℚ)) (Finset.card_sdiff_add_card_eq_card ha)
  rw [Nat.cast_add] at he
  exact he.symm.le.trans (add_le_add (le_refl _) hh)
end Iris71.Geo.Flow
end
end

/- IrisDrowsyFare -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual MvPolynomial
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {C Z₀ J : Ideal R} {P : Phase} {s : K} {F : R}
variable {G : Decoders} {Γ t : Finset K} {h d : ℕ} {k u l g η : ℚ}
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem drowsy_paid (q : PlaneLaw Z₀ F d) (hp : Parent Z₀ false) (hv : dim (planeIdeal Z₀) = 3)
    (hx : 1 ≤ planeX F) (ha : planeA F < p7000) (hb : 1 ≤ planeA F)
    (hg : degreeG Z₀ = g) (h₁ : g ≤ 3400) (hj : degreeJ Z₀ ≤ 300000)
    (h₂ : (planeX F:ℚ)*degreeJ Z₀ ≤ 570000000) (hp' : ParentProbe Z₀ F)
    (pk : Packet72 G s t h) (ht : Tuning72 P h) (hc : 2*max (59900+(P.L₀:ℚ)) ((510+P.L₀)/θ) ≤ P.L₂) (hΓ : Γ ⊆ t)
    (hz : On G s Z₀ Γ) (hr : Clear Z₀ G s Γ)
    (hf : Fare72 P (depthM Z₀) (depthN Z₀) g (planeX F) (planeY F) k u l) :
    reciprocal k*Γ.card ≤
      row (planeX F) (planeY F) (planeHeight F) k u l (curveRate72 (depthM Z₀)) (graphArea Z₀) := by
  obtain ⟨L,hL⟩ := proper_cut hp.prime (graph_proper hp.seeds) (show dim Z₀ = 2+1 from hp.size)
  have hfee := ((graph_fee hp.size).trans hg).le
  have hd := depth_order hp.size
  have h₀ := (Nat.cast_nonneg _).trans (depth_height q)
  have hpos := hf.prices hd (h₀.trans ((Dual.slope.le_fee hd).trans hfee))
  have hpos' := (reciprocal_eighth k).trans hpos.2.2
  have hpos'' := (reciprocal_nn k).trans hpos'
  have hw : 0 ≤ curveRate72 (depthM Z₀) := mul_nonneg (by norm_num) (h₀.trans hd)
  have hm := (depth_global q hp.size (hg.le.trans h₁)).trans (show (3400:ℚ)/θ ≤ 20000 by norm_num [θ])
  have hx' : (1:ℚ) ≤ planeX F := by exact_mod_cast hx
  have ha' : 0 ≤ planeHeight F := by unfold planeHeight;positivity
  apply graph_charge hL hp.prime hp.size hp.seeds hz hx' (Nat.cast_nonneg _) ha'
    hpos.2.1 hpos'' hw
  intro C hC Γ' hsub h'
  obtain ⟨hc',hl,he,hs⟩ := hL.has C hC
  have hvac := row_vacant (k:=k) (y:=planeY F) hs.le hx' (Nat.cast_nonneg _) ha'
    hpos.2.1 hpos'' hw
  by_cases hs' : Nonconstant C 3
  · have hb' := graph_span hL hp.prime hp.size hp.seeds hC hs'
      (le_refl _) (show mixed Z₀ [B₂,S,T] ≤ 2*depthM Z₀ by unfold depthM;linarith) hd
    have hr' := hr.weaken hl hsub
    by_cases hi : PairFull C
    · have hu := regular_choice q hp hv hj h₂ hc' hs hs' hl hi he hp'
      obtain ⟨H,Q,b,hX,hY,hA⟩ := law_choice q hp hl hb' (hg.le.trans h₁) ha hi hu
      exact b.charge72 h' pk ht (hsub.trans hΓ) hr' hc hfee hX hY hf hA hw
    have hu := static_paid72 hb' hp (drowsy_full q hb) hl hi h' hr' pk ht (hsub.trans hΓ) hm
    exact ((mul_le_mul_of_nonneg_left hu (reciprocal_nn k)).trans
      (le_add_of_nonneg_left (mul_nonneg hpos'' (positive2 hs.le (frame_good ..) (frame_good ..))))).trans hvac
  have hu := graph_vertical hp (drowsy_full q hb) hc' hs hl he hs' h'
  exact ((mul_le_mul hpos' hu (Nat.cast_nonneg _) hpos'').trans
    (le_add_of_nonneg_right (mul_nonneg (reciprocal_nn k)
      (mul_nonneg hw (positive2 hs.le (frame_good ..) S_good))))).trans hvac
end Iris71.Geo.Flow
end
end

/- IrisDrowsyTrial -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {Z₀ J : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F Q N D₀ : R} {d : ℕ}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {family : Family} {top ρ : ℕ}
namespace Flow
variable {P : Phase} {k u l v : ℚ}
structure DrowsyTrial (P : Phase) (z : Entry) (Z₀ : Ideal R) (F : R) (d : ℕ) (Γ : Finset K) : Prop where
  parent : Parent Z₀ false
  view : dim (planeIdeal Z₀) = 3
  law : PlaneLaw Z₀ F d
  total : 1 ≤ planeX F
  inactive : planeB F = 0
  size : degreeG Z₀ = z.G
  left : degreeI Z₀ = 0
  right : degreeJ Z₀ = z.R
  cap : z.R ≤ 300000
  usable : z.N = 0 ∨ z.N*Census.scale + curveLoss z.G ≤ Γ.card
  paid : ∀ k u l : ℚ, Fare72 P (depthM Z₀) (depthN Z₀) z.G (planeX F) (planeY F) k u l →
    reciprocal k*Γ.card ≤
      row (planeX F) (planeY F) (planeHeight F) k u l (curveRate72 (depthM Z₀)) (graphArea Z₀)
theorem DrowsyTrial.factor (q : DrowsyTrial P z Z₀ F d Γ) :
    Link.jet θ (indexS Z₀) (indexX Z₀) ≤ z.R := by
  have hh := graph_price q.parent.size
  rwa [q.left,q.right,mul_zero,zero_add] at hh
theorem DrowsyTrial.loss (q : DrowsyTrial P z Z₀ F d Γ) :
    extra (planeX F) (planeY F) (depthM Z₀) (depthN Z₀)
      (curveRate72 (depthM Z₀)) ≤ curveLoss z.G := by
  have hx := depth_width q.parent.size q.law
  have hy := depth_height q.law
  have ho := depth_order q.parent.size
  have hm := (show (1:ℚ) ≤ planeX F by exact_mod_cast q.total).trans hx
  have hm' := le_trans (by norm_num : (0:ℚ) ≤ 1) hm
  apply (extra_bound ho hx (hy.trans ho) ((Nat.cast_nonneg _).trans hy)).trans
  have hh := pow_le_pow_left₀ hm' (depth_global q.law q.parent.size q.size.le) 2
  unfold curveRate72 curveLoss
  linarith only [hh,mul_le_mul_of_nonneg_left hm hm',hm']
theorem DrowsyTrial.bill (q : DrowsyTrial P z Z₀ F d Γ)
    (hf : Fare72 P (depthM Z₀) (depthN Z₀) z.G (planeX F) (planeY F) k u l) (hv : 0 ≤ v)
    (hr : u*((planeY F+1/2:ℚ)*indexX Z₀)+l*(indexS Z₀+planeX F*indexX Z₀) ≤
      v*Link.jet θ (indexS Z₀) (indexX Z₀)) :
    reciprocal k*z.N*Census.scale ≤ z.R*v := by
  have ho := depth_order q.parent.size
  have hg := (graph_fee q.parent.size).trans q.size
  have hn := (Nat.cast_nonneg _).trans (depth_height q.law)
  have h₀ := hf.prices ho (hn.trans ((Dual.slope.le_fee ho).trans hg.le))
  have hh := (q.paid k u l hf).trans (row_plane q.law q.parent.prime q.parent.size
    q.parent.seeds q.view q.total h₀.2.1 (by linarith only [h₀.2.2]))
  have hi := (graph_index q.parent.size).jet_nn Dual.slope
  have ht := mul_le_mul_of_nonneg_left q.factor hv
  rcases q.usable with he|he
  · rw [he,mul_zero,zero_mul]
    exact mul_nonneg (hi.trans q.factor) hv
  linarith only [hr,ht,hh,mul_le_mul_of_nonneg_left (add_le_add_right q.loss
    (z.N*Census.scale) |>.trans he) (reciprocal_nn k)]
end Flow
end Iris71.Geo
end
end
/- IrisEchoCycle -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {g : Decoders} {s z : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
def rotateB : BaseField ≃+* BaseField :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv (frobeniusEquiv L K1.p))
def rotate : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω rotateB
theorem rotate_poly (u : Polynomial L) :
    rotate (algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField u)) =
      algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField (u.map (frobenius L K1.p))) := by
  rw [rotate,IsAlgClosure.equivOfEquiv_algebraMap,rotateB,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl
theorem rotate_label (z : K) : rotate (label z) = label (Soft.Twist.σ z) := by
  simp only [label,RingHom.comp_apply,rotate_poly,Polynomial.map_C]
  change algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField
    (Polynomial.C ((algebraMap K L z)^K1.p))) =
    algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField
    (Polynomial.C (algebraMap K L (z^K1.p))))
  rw [map_pow (algebraMap K L)]
def rev : Equiv.Perm (Fin 5) := Equiv.swap 3 4
theorem coordinates (p : Packet72 g s t h) (q : Span72 h) (hz : z ∈ t)
    (i : Fin 5) (hi : i ≠ 4) : point g s z (rev i) = rotate (point g s z i) := by
  obtain ⟨r,B,V,F,a,b,_⟩ := p.input q.low q.high
  have h₀ := b.fixedL hz
  have h₁ := congrArg Polynomial.derivative h₀
  have h₂ := congrArg (Polynomial.hasseDeriv 2) h₀
  rw [Polynomial.derivative_map] at h₁
  rw [Polynomial.hasseDeriv_map] at h₂
  let f := (algebraMap BaseField Ω).comp (algebraMap (Polynomial L) BaseField)
  have hu (u : Polynomial L) (hu : u.map (frobenius L K1.p) = u) : f u = rotate (f u) := by
    rw [show f u = algebraMap BaseField Ω (algebraMap (Polynomial L) BaseField u) from rfl,
      rotate_poly,hu]
  fin_cases i
  · exact hu _ h₀
  · exact hu _ h₁
  · exact hu _ h₂
  · rw [show rev (Fin.mk 3 (by decide)) = 4 by decide]
    change point g s z 4 = rotate (point g s z 3)
    rw [third,fourth,map_sub,rotate_label,rotate_label]
  exact (hi rfl).elim
end Iris71.Geo.Echo
end
end

/- IrisEchoLaw -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {g : Decoders} {s z : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
def twist : R ≃+* R :=
  (MvPolynomial.mapEquiv (Fin 5) rotate).trans (renameEquiv Ω rev).toRingEquiv
theorem twist_apply (F : R) : twist F = rename rev (MvPolynomial.map rotate.toRingHom F) := rfl
theorem twist_const (a : Ω) : twist (C a) = C (rotate a) := by
  rw [twist_apply,map_C,rename_C]
  rfl
theorem twist_var (i : Fin 5) : twist (MvPolynomial.X i) = MvPolynomial.X (rev i) := by
  rw [twist_apply,map_X,rename_X]
theorem twist_deg (F : R) (i : Fin 5) : degreeOf (rev i) (twist F) = degreeOf i F := by
  rw [twist_apply,degreeOf_rename_of_injective rev.injective,degreeOf_eq_sup,
    support_map_of_injective _ rotate.toRingHom.injective,←degreeOf_eq_sup]
theorem twist_width (F : R) : planeX (twist F) = planeX F := by
  unfold planeX wt
  rw [twist_apply,support_rename_of_injective rev.injective,
    support_map_of_injective _ rotate.toRingHom.injective,Finset.sup_image]
  apply Finset.sup_congr rfl
  intro m _
  change Finsupp.mapDomain rev m (rev 0) + Finsupp.mapDomain rev m (rev 1) +
      Finsupp.mapDomain rev m (rev 2) = m 0+m 1+m 2
  simp only [Finsupp.mapDomain_apply_of_injective rev.injective]
theorem evaluated (p : Packet72 g s t h) (q : Span72 h) (hz : z ∈ t) (F : R)
    (hb : planeB F = 0) :
    aeval (point g s z) (twist F) = rotate (aeval (point g s z) F) := by
  let a := (aeval (R:=Ω) (point g s z)).toRingHom
  change ((a.comp twist.toRingHom) F = (rotate.toRingHom.comp a) F)
  apply hom_congr_vars _ _ rfl
  · ext u
    simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
      twist_const,a,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,aeval_C,
      Algebra.algebraMap_self_apply]
  intro i hi _
  have he : i ≠ 4 := by rintro rfl;exact (mem_vars_iff_degreeOf_ne_zero.mp hi) hb
  change aeval (point g s z) (twist (MvPolynomial.X i)) = rotate (aeval (point g s z) (MvPolynomial.X i))
  rw [twist_var,aeval_X,aeval_X]
  exact coordinates p q hz i he
end Iris71.Geo.Echo
end
end


section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry.Lough
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
open Window Inlet7101
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
    {v r : ι → k} {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k}
    {m n a d : ℕ}
theorem missing_tight {T : Finset ι} {x : σ → k} {e : ℕ}
    (hv : Function.Injective v) (hn : ∀ i ∈ T, v i ≠ 0)
    (ht : e+4340+d ≤ T.card) (hb : eval x B ≠ 0)
    (H : Finset ι) (he : ∀ i ∈ T, eval x (tests d v r B G i) = 0 ↔ i ∈ H) :
    (mat d e (min e 4340) T v r B G).det ∈ thick x (e - (T \ H).card) ∧
    ((T \ H).card = e → eval x (mat d e (min e 4340) T v r B G).det ≠ 0) := by
  have he' : T.filter (fun i => eval x (tests d v r B G i) ≠ 0) = T \ H := by
    ext i
    rw [mem_filter,Finset.mem_sdiff]
    exact and_congr_right fun hi => not_congr (he i hi)
  constructor
  · by_cases heq : (T \ H).card ≤ e
    · apply local_order hv hn (min_le_left ..) (by omega) hb
      rw [he']
      omega
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      exact in_thick.mpr fun _ h => by omega
  · intro heq
    have hs := congrArg (eval x)
      (Inlet7101.scale (e:=e) (k:=min e 4340) (d:=d) (c:=r) (B:=B) (G:=G) hv hn (min_le_left ..) (by omega))
    rw [map_mul,map_mul,map_pow (eval x) B (spanCost _)] at hs
    intro h
    rw [h,mul_zero] at hs
    refine mul_ne_zero (pow_ne_zero _ hb) (raw_exact hv hn ?_) hs.symm
    rw [←heq,←he']
    congr 1
    exact filter_congr fun i hi => by simp [twist,pow_ne_zero _ (hn i hi)]
theorem test_tight (v r : ι → k) (hv : Function.Injective v)
    (hn : ∀ i ∈ S, v i ≠ 0) (hb : ∀ z ∈ c, eval (j z) B ≠ 0)
    (hon : ∀ g ∈ P, ∀ z ∈ c, eval (j z) g = 0)
    (he : ∀ z ∈ c, ∀ i ∈ S, eval (j z) (tests d v r B G i) = 0 ↔ i ∈ A z)
    (hc : WeightCap w n B) (hg : ∀ l ≤ d, WeightCap w (m+l*n) (G l))
    {T : Finset ι} (ht : T ⊆ S)
    {e : ℕ} (hsize : e+4340+d ≤ T.card) {z : «Z»} (hz : z ∈ c) (hmiss : (T \ A z).card = e) :
    ∃ g : R, g ∉ P ∧ WeightCap w (e*m+spanCost (e-min e 4340)*n) g ∧
      ∀ y ∈ c, g ∈ thick (j y) (e - (T \ A y).card) := by
  have hi (y : «Z») (hy : y ∈ c) :=
    missing_tight hv (fun i h => hn i (ht h)) hsize (hb y hy)
      (A y) (v := v) (r := r) (G := G) (fun i h => he y hy i (ht h))
  exact ⟨_,fun hh => (hi z hz).2 hmiss (hon _ hh z hz),Inlet7101.price (min_le_left ..) hc hg,fun y hy => (hi y hy).1⟩
end Koala73.Geometry.Lough
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
open Quoin72
namespace Weights
theorem fit_tight {a m n q : ℕ} {u M : ℚ} (ha : 0 < a) (hm : m ≤ 10*a) (hn : n ≤ 2*a)
    (hq : q ≤ 83829) (ht : 259989*(a : ℚ) ≤ M) (hu : 0 ≤ u)
    (he : u*M ≤ ↑(q*m + Window.spanCost (q-min q 4340)*n)+1) :
    u/262144 ≤ 49753/100000 * ((q : ℚ)/262144-450/262144)^2 + 1/81000 := by
  have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
  have hh : 4*(q*m + Window.spanCost (q-min q 4340)*n) ≤ 4*(83829*(10*a))+ (q-min q 4340)*(q-min q 4340)*(2*a) := by
    rw [mul_add,← mul_assoc 4 (Window.spanCost (q-min q 4340)),mul_comm 4 (Window.spanCost (q-min q 4340))]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hq hm))
      (Nat.mul_le_mul (Window.span_le (q-min q 4340)) hn)
  have hh' : 4*((q : ℚ)*m + Window.spanCost (q-min q 4340)*(n : ℚ)) ≤
      4*(83829*(10*(a : ℚ)))+ ((q-min q 4340 : ℕ) : ℚ)*↑(q-min q 4340 : ℕ)*(2*a) := by exact_mod_cast hh
  have lower : ((q-min q 4340 : ℕ) : ℚ)*↑(q-min q 4340 : ℕ) ≤ (96/100:ℚ)^2*((q:ℚ)-450)^2 := by
    rcases le_total q 4340 with h|h
    · rw [min_eq_left h,Nat.sub_self,Nat.cast_zero,mul_zero]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · rw [min_eq_right h,Nat.cast_sub h,←mul_pow]
      have h₁ : (4340:ℚ) ≤ q := by exact_mod_cast h
      have h₂ : (q:ℚ) ≤ 83829 := by exact_mod_cast hq
      rw [←pow_two]
      push_cast
      apply pow_le_pow_left₀ _ _ 2 <;> linarith only [h₁,h₂]
  have lm := mul_le_mul_of_nonneg_right lower (by positivity : (0:ℚ) ≤ 2*a)
  push_cast at he
  apply (mul_le_mul_iff_right₀ (show 0 < (a : ℚ) by positivity)).mp
  linarith only [ha',hh',lm,he,mul_le_mul_of_nonneg_left ht hu,
    mul_nonneg (Nat.cast_nonneg (α := ℚ) a) (sq_nonneg ((q : ℚ)-450))]
end Weights
end Koala73.Geometry
end
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Geometry
open MvPolynomial Finset Filter
open scoped Classical
variable {σ k : Type*} [Field k]
local notation "R" => MvPolynomial σ k
variable {«Z» : Type*} {c u : Finset «Z»} {P : Ideal (MvPolynomial σ k)} {j : «Z» → σ → k}
    {w : σ → ℕ} {b : ℚ} {L : ℕ}
open Quoin72 Window
variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {A : «Z» → Finset ι}
    {v r : ι → k} {B : MvPolynomial σ k} {G : ℕ → MvPolynomial σ k}
    {m n a d : ℕ}
theorem Weights.contradiction_tight (W : Weights c j w P 262144) (h : Codes c S A)
    (ha : 0 < a) (hm : m ≤ 10*a) (hn : n ≤ 2*a)
    (htot : 259989*(a : ℚ) ≤ W.total) (ha' : ∀ z ∈ c, 20000 * W.m z ≤ W.total)
    (v r : ι → k) (hv : Function.Injective v) (hv' : ∀ i ∈ S, v i ≠ 0)
    (hb : ∀ z ∈ c, eval (j z) B ≠ 0)
    (hon : ∀ g ∈ P, ∀ z ∈ c, eval (j z) g = 0)
    (he : ∀ z ∈ c, ∀ i ∈ S, eval (j z) (tests 132697 v r B G i) = 0 ↔ i ∈ A z)
    (hc : WeightCap w n B) (hg : ∀ l ≤ 132697, WeightCap w (m+l*n) (G l)) : False := by
  have hp : 0 < W.total := lt_of_lt_of_le (by positivity) htot
  let D := W.law_quoin72 hp ha'
  apply Quoin72.force h D
  intro z hz T ht e hs he'
  obtain ⟨g,hg',hc',ho⟩ := Lough.test_tight v r hv hv' hb hon he hc hg ht hs hz he'
  -- A test can only miss coordinates outside the anchor's own agreement set.
  have hq : e ≤ 83829 := by
    have hsmall : T \ A z ⊆ S \ A z := by
      intro x hx
      exact mem_sdiff.mpr ⟨ht (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    have hbound := card_le_card hsmall
    rw [he',card_sdiff_of_subset (h.contained z hz),h.size] at hbound
    have hmany := h.many z hz
    omega
  let t (y : «Z») := e - (T \ A y).card
  have hd : 0 ≤ D.expect (fun y => (t y : ℚ)) :=
    sum_nonneg fun i hi => mul_nonneg (D.nonneg i hi) (Nat.cast_nonneg _)
  exact fit_tight ha hm hn hq htot hd (W.expect_cut_quoin72 hp ha' hg' hc' t
    (fun y _ => (Nat.sub_le _ _).trans (hq.trans (by decide))) ho)
end Koala73.Geometry
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative Koala73.Window
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Polynomial Classical
open QuoinScreen72
variable {r : I → K} {g : Decoders} {t u : Finset K} {a d h : ℕ} {s z : K}
variable {σ : Type} {x : K → σ → Ω}
variable {B : MvPolynomial σ Ω} {G : ℕ → MvPolynomial σ Ω}
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {P : Ideal (MvPolynomial σ Ω)} {v : σ → ℕ}
theorem Reads.screenTight (hg : Agreement g s t h) (hd : h ≤ 1626) (hs : u ⊆ t)
    (hc : Reads x g u B G 136587) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hB : WeightCap v 2 B) (hG : ∀ l ≤ 136587, WeightCap v (10+l*2) (G l))
    (hon : ∀ q ∈ P, ∀ z ∈ u, eval (x z) q = 0)
    (i : σ) (hi : v i ≤ 10) (hv : ∀ y : K, MvPolynomial.X i - C (x y i) ∉ P)
    (W : Weights u x v P 262144) : W.total < 260000 := by
  by_contra! hw
  obtain ⟨r,U,V,F,a,H,hfull,hdeg⟩ := hg
  have hcap : 131071 + U.natDegree - a ≤ 136587 := by omega
  have hcap₂ : 131071 + U.natDegree - a ≤ 132697 := by omega
  obtain ⟨y,hy⟩ := except_one71 H.toPacket hcap
  let c := u.filter fun z => z ≠ y
  have hu : c ⊆ u := filter_subset _ _
  have h : Koala73.Quoin72.Codes c univ (fun z => marks r (g z)) := by
    refine ⟨by rw [card_univ,IRSProfile.card_index],fun _ _ => subset_univ _,
      fun z hz => hfull _ (hs (hu hz)),fun z hz => hy z (hs (hu hz)) (mem_filter.mp hz).2,
      fun z hz z' hz' hne => pair_bound71 H.toPacket hcap (hs (hu hz)) (hs (hu hz')) hne⟩
  have hL (z : K) : WeightCap v 10 (MvPolynomial.X i - C (x z i)) :=
    ((WeightCap.var (w := v) _).mono hi).sub ((WeightCap.const _).mono (Nat.zero_le _))
  let D := W.trim hu
  have ht : 259989*(↑(1 : ℕ) : ℚ) ≤ D.total := by
    have hq := W.retain hu (by decide) (hv y) (hL y) (by
      intro z hz hu'
      have hzy : z = y := by
        by_contra hne
        exact hu' (mem_filter.mpr ⟨hz,hne⟩)
      rw [map_sub,eval_X,eval_C,hzy,sub_self])
    change W.total - ((↑(10 : ℕ) : ℚ)+1) ≤ D.total at hq
    norm_num at hq ⊢
    linarith only [hw,hq]
  have ha (z : K) (hz : z ∈ c) : 20000*D.m z ≤ D.total := by
    have he := D.atom (by decide) (hv z) (hL z) hz (by rw [map_sub,eval_X,eval_C,sub_self])
    norm_num at he ht
    linarith only [he,ht]
  refine D.contradiction_tight h (by decide) (by decide) (by decide) ht ha
    offset (embedK ∘ r) offset_inj (fun i _ => offset_ne i)
    (fun z hz => hb _ (hu hz)) (fun q hq z hz => hon _ hq _ (hu hz)) ?_ hB (fun l hl => hG l (by omega))
  intro z hz i _
  have hd₂ : Reads x g u B G 132697 := fun z hz l hl => hc z hz l (by omega)
  rw [hd₂.test (hu hz) ((H.degree _ (hs (hu hz))).trans hcap₂),mul_eq_zero,
    map_eq_zero_iff _ embedK.injective,sub_eq_zero,marks,mem_filter]
  simp only [mem_univ,true_and,pow_ne_zero _ (hb _ (hu hz)),false_or]
end Iris71.Geo.Ruling.Tuned
end
end

/- IrisRulingTariff -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
open QuoinScreen72
variable {g : Decoders} {t u : Finset K} {h : ℕ} {s z : K}
variable {σ : Type} {x : K → σ → Ω}
variable {B U : MvPolynomial σ Ω} {G : ℕ → MvPolynomial σ Ω}
variable {P : Ideal (MvPolynomial σ Ω)} {v : σ → ℕ} {μ : K → ℚ} {b : ℚ}
theorem Reads.tariffTight (hg : Agreement g s t h) (hd : h ≤ 1626) (hs : u ⊆ t)
    (hc : Reads x g u B G 136587) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hB : WeightCap v 2 B) (hG : ∀ l ≤ 136587, WeightCap v (10+l*2) (G l))
    (hon : ∀ q ∈ P, ∀ z ∈ u, eval (x z) q = 0)
    (i : σ) (hi : v i ≤ 10) (hv : ∀ y : K, MvPolynomial.X i - C (x y i) ∉ P)
    (hm : ∀ z ∈ u, 0 ≤ μ z) (hn : 0 ≤ b) (ha : Allowance u x v P μ b) :
    ∑ z ∈ u, μ z ≤ 65000*b := by
  by_contra! hl
  let M := ∑ z ∈ u, μ z
  have hM : 0 < M := (mul_nonneg (by norm_num) hn).trans_lt hl
  let W : Weights u x v P 262144 := {
    m := fun z => 260000/M * μ z
    pos := fun z hz => mul_nonneg (by positivity) (hm z hz)
    cut := by
      intro f n hf hc t ht ho
      simp only [mul_assoc,←Finset.mul_sum]
      rw [div_mul_eq_mul_div,div_le_iff₀ hM]
      have h₀ : 65000*b ≤ M := hl.le
      linarith only [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℚ) n),ha hf hc t ht ho,hM]
    }
  have hl' := hc.screenTight hg hd hs hb hB hG hon i hi hv W
  apply (lt_irrefl (260000:ℚ))
  apply lt_of_eq_of_lt _ hl'
  change 260000 = ∑ z ∈ u, 260000/M*μ z
  rw [← Finset.mul_sum]
  exact (div_mul_cancel₀ _ hM.ne').symm
theorem Reads.recoverTight (hg : Agreement g s t h) (hd : h ≤ 1626) (hs : u ⊆ t)
    (hc : Reads x g u B G 136587) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hon : ∀ z ∈ u, x z ∈ zeroLocus Ω P) (hv : ∀ y : Ω, U - C y ∉ P)
    (hm : ∀ z ∈ u, 0 ≤ μ z) (hn : 0 ≤ b)
    (ha : Allowance u (fun z i => eval (x z) (inputs U B G i)) ticket
      (P.comap (aeval (R:=Ω) (inputs U B G))) μ b) :
    ∑ z ∈ u, μ z ≤ 65000*b := by
  refine Reads.tariffTight (B := MvPolynomial.X (some none)) (G := fun l => MvPolynomial.X (some (slot71 l)))
    hg hd hs ?_ ?_ (WeightCap.var (w := ticket) (some none))
    (fun l _ => (WeightCap.var (w := ticket) _).mono (price_slot71 10 2 l)) ?_
    none (by decide) ?_ hm hn ha
  · intro z hz l hl
    simp only [eval_X,input_slot hl]
    exact hc z hz _ hl
  · intro z hz
    rw [eval_X]
    exact hb z hz
  · intro f hf z hz
    rw [← mapped_eval (F := inputs U B G) (x := x z) (fun _ => rfl),←aeval_eq_eval]
    exact hon z hz _ hf
  · intro z he
    rw [Ideal.mem_comap,map_sub,aeval_X,aeval_C] at he
    exact hv _ he
end Iris71.Geo.Ruling.Tuned
end
end

/- IrisRulingLadder -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {σ : Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable {x : K → σ → Ω} {P J : Ideal (MvPolynomial σ Ω)}
variable {n h : ℕ} {B : MvPolynomial σ Ω} {G : ℕ → MvPolynomial σ Ω} {t u : Finset K}
variable {D : Submodule Ω (MvPolynomial σ Ω)} {s : K} {g : Decoders}
theorem Ladder.mass_boundTight (q : Ladder P D B G)
    (hg : Agreement g s t h) (hd : h ≤ 1626) (hs : u ⊆ t)
    (hc : Reads x g u B G 136587) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hi : Set.InjOn x ↑u) (hp : J.IsPrime) (hle : P ≤ J) (hdim : dim J = n) :
    mass x u n J ≤ 65000^n * mixed J (List.replicate n D) := by
  induction n generalizing J u with
  | zero =>
    rw [pow_zero,one_mul,List.replicate_zero]
    exact mass_zero hp hdim hi
  | succ n ih =>
    obtain ⟨U,hv,hfit⟩ := q.moves J hp hle (by omega)
    let m z := (probe (x z)).mass (n+1) J
    let v := u.filter (fun z => x z ∈ zeroLocus Ω J)
    have hu : v ⊆ u := filter_subset _ _
    have hon : ∀ z ∈ v, x z ∈ zeroLocus Ω J := fun _ hz => (mem_filter.mp hz).2
    have he : mass x u (n+1) J = ∑ z ∈ v, m z := by
      symm
      refine Finset.sum_subset hu ?_
      intro z hz hn
      exact probe_away (fun h => hn (mem_filter.mpr ⟨hz,h⟩))
    have hm : ∀ z ∈ v, 0 ≤ m z := fun _ _ => JetTest.nonneg _ hdim.le
    have hl : ProperList (List.replicate n D) := ProperList.replicate q.good n
    have hpos : 0 ≤ 65000^n * mixed J (D :: List.replicate n D) :=
      mul_nonneg (by positivity) (mixed_nonneg (hl.cons q.good) (by simp [hdim]))
    have hc' : Reads x g v B G 136587 := fun z hz => hc z (hu hz)
    rw [he,List.replicate_succ,pow_succ',mul_assoc]
    refine hc'.recoverTight hg hd (hu.trans hs) (fun z hz => hb z (hu hz)) hon hv hm hpos ?_
    intro f k hf hf' τ _ hτ
    let a := aeval (R:=Ω) (inputs U B G) f
    have ha : a ∉ J := hf
    have ha' : a^4 ∉ J := fun h => ha (hp.mem_of_pow_mem 4 h)
    have hτ' : ∀ z ∈ v, a^4 ∈ thick (x z) (4*τ z) :=
      fun z hz => thick_four (mapped_thick (F:=inputs U B G) (fun _ => rfl) (hτ z hz))
    have H := mass_charge hp hdim hl (List.length_replicate ..) q.good ha' (hfit hf')
      (fun J' hp' hj' hd' => ih (u:=v) (J:=J') (hu.trans hs) hc'
        (fun z hz => hb z (hu hz)) (hi.mono hu) hp' (hle.trans hj') hd')
      (by positivity) (fun z => 4*τ z) hτ'
    refine le_trans (le_of_eq ?_) H
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by dsimp [m];push_cast;ring
end Iris71.Geo.Ruling.Tuned
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
variable {κ₀ : ℕ}
open Koala73.Geometry MvPolynomial Finset Flow Atlas71
open Atlas71.Multi (mixed)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {H f : Raw} {d w n h : ℕ} {a : Fin 2 → ℕ} {M : Motor}
variable {P J : Ideal R} {g : Decoders} {s : K} {t Γ Λ : Finset K} {x : K → Fin 5 → Ω}
theorem Agrees.inj72 (e : Agrees x g s Γ) (hg : Tuned.Agreement g s t h) (hs : Γ ⊆ t) :
    Set.InjOn x ↑Γ := by
  intro z hz y hy he
  apply Tuned.jets_inj hg hs hz hy
  rw [←e z hz,←e y hy,he]
theorem Shifted.reads72 (q : Shifted f P x g s Γ) (r : BaseReading f P d w) :
    Tuned.Reads x g Γ (includeRaw (implicitMotor f).B)
      (fun i => includeRaw ((implicitMotor f).num i)) 136587 := by
  have he := implicit_reads72 q.static (fun z hz => (implicit_sep _).mpr (q.sep z hz))
  intro z hz i hi
  rw [q.agrees.static (r.speed.tile_G i) z hz,q.agrees.static r.speed.tile_B z hz]
  exact he z hz i hi
theorem Shifted.active72 (q : Shifted f P x g s Γ) (r : BaseReading f P d w) (p : Graph P H) :
    Tuned.Reads x g Γ (includeRaw (activeMotor H).B)
      (fun i => includeRaw ((activeMotor H).num i)) 136587 :=
  fun z hz i hi => p.recover r.main r.live (q.on z hz) (q.live r z hz) i _
    (q.reads72 r z hz i hi)
theorem Speed.mass72 (q : Speed M d w a)
    (ha : ∀ i, 0 < a i ∨ ∃ c : Ω, v (seedSlot slots i) - C c ∈ J)
    (hp : J.IsPrime) (hn : dim J = n)
    (hg : Tuned.Agreement g s t h) (hh : h ≤ 5516) (hf : κ₀ = 65865 ∨ κ₀ = 65000 ∧ h ≤ 1626) (hs : Γ ⊆ t) (hi : Set.InjOn x ↑Γ)
    (hc : Tuned.Reads x g Γ (includeRaw M.B) (fun i => includeRaw (M.num i)) 136587)
    (hb : ∀ z ∈ Γ, eval (x z) (includeRaw M.B) ≠ 0) :
    Ruling.mass x Γ n J ≤ (κ₀:ℚ)^n * mixed J (List.replicate n (tile slots d w a 2)) := by
  have u := (Tuned.Coverage.of_coordinates q.positive (q.positive.trans q.range) ha).ladder
    q.range q.tile_B (fun i _ => q.tile_G i)
  rcases hf with rfl|⟨rfl,ht⟩
  · exact u.mass_bound hg hh hs hc hb hi hp le_rfl hn
  exact u.mass_boundTight hg ht hs hc hb hi hp le_rfl hn
end Iris71.Geo.Ruling
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
variable {κ₀ : ℕ}
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
local notation "v" => MvPolynomial.X
variable {P J : Ideal R} {L : List (Ideal R)} {u : Finset K} {x : K → Fin 5 → Ω}
variable {g : R} {D E : System} {c : Ω}
theorem slice_main72 (hp : Parent P false) (hD : Good D) (hs : ∀ z ∈ u, x z 3 = c)
    (hz : ∀ z ∈ u, x z ∈ zeroLocus Ω P)
    (h : ∀ J : Ideal R, J.IsPrime → dim J = 2 → mass x u 2 J ≤ (κ₀:ℚ)^2 * mixed J [D,D]) :
    (u.card:ℚ) ≤ (κ₀:ℚ)^2 * mixed P [S,D,D] := by
  obtain ⟨L,H⟩ := proper_cut (n:=2) hp.prime (seed_first hp.seeds c) hp.size
  have hl : ProperList [D,D] := by simpa [ProperList] using hD
  have hh := mass_cut H hl rfl S_good (slicing_mem c)
    (fun J hj => h J (H.has J hj).1 (H.has J hj).2.2.2) (by positivity) (slice_thick hs)
  rw [Nat.cast_one,one_mul] at hh
  exact (mass_card hp.prime hp.size hz).trans hh
theorem slice_error72 (hp : Parent P false) (hD : Good D) (hE : Good E)
    (hs : ∀ z ∈ u, x z 3 = c) (hz : ∀ z ∈ u, x z ∈ zeroLocus Ω P)
    (H : Divisor P (g^2) 2 L) (hq : g^2 ∈ D) (hg : ∀ z ∈ u, eval (x z) g = 0)
    (he : ∀ J ∈ L, J.IsPrime → v 3-C c ∉ J)
    (h : ∀ J : Ideal R, J.IsPrime → dim J = 1 → mass x u 1 J ≤ (κ₀:ℚ) * mixed J [E]) :
    2*(u.card:ℚ) ≤ (κ₀:ℚ) * mixed P [D,S,E] := by
  have hl : ProperList [E] := by simpa [ProperList] using hE
  have hh : ∀ J ∈ L, mass x u 2 J ≤ (κ₀:ℚ) * mixed J [S,E] := by
    intro J hj
    obtain ⟨hj',_,_,hd⟩ := H.has J hj
    obtain ⟨L',H'⟩ := proper_cut (n:=1) hj' (he J hj hj') hd
    have ht := mass_cut H' hl rfl S_good (slicing_mem c)
      (fun J' hj => h J' (H'.has J' hj).1 (H'.has J' hj).2.2.2) (by positivity) (slice_thick hs)
    simpa only [Nat.cast_one,one_mul] using ht
  have hτ (z : K) (hz : z ∈ u) : g^2 ∈ thick (x z) 2 := by
    rw [thick_eq_pow]
    exact Ideal.pow_mem_pow (thick_one.mpr (by rw [aeval_eq_eval];exact hg z hz)) _
  have hu := mass_cut H (hl.cons S_good) rfl hD hq hh (by positivity) hτ
  rw [Nat.cast_ofNat] at hu
  exact (mul_le_mul_of_nonneg_left (mass_card hp.prime hp.size hz) (by norm_num)).trans hu
end Iris71.Geo.Ruling
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
variable {κ₀ : ℕ}
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
local notation "v" => MvPolynomial.X
variable {P J : Ideal R} {L : List (Ideal R)} {Γ t : Finset K} {x : K → Fin 5 → Ω}
variable {g : Koala73.Slices.Decoders} {s : K} {d w a b h k l : ℕ}
variable {H f : Raw} {M : Motor} {c : Ω} {e : Fin 2 → ℕ}
theorem Shifted.main72 (q : Shifted f P x g s Γ) (hp : Parent P false)
    (r : BaseReading f P d w) (p : Graph P H)
    (b₀ : Speed (activeMotor H) k l e) (ha : ∀ i, 0 < e i)
    (hg : Tuned.Agreement g s t h) (hh : h ≤ 5516) (hf : κ₀ = 65865 ∨ κ₀ = 65000 ∧ h ≤ 1626) (hs : Γ ⊆ t) (hx : ∀ z ∈ Γ, x z 3 = c)
    (hn : ∀ z ∈ Γ, eval (x z) (includeRaw (Flow.slope H)) ≠ 0) :
    (Γ.card:ℚ) ≤ (κ₀:ℚ)^2 * mixed P [S,tile slots k l e 2,tile slots k l e 2] := by
  apply slice_main72 (κ₀:=κ₀) hp (box_good ..) hx q.on
  intro J hj hd
  exact b₀.mass72 (fun i => .inl (ha i)) hj hd hg hh hf hs (q.agrees.inj72 hg hs) (q.active72 r p) hn
theorem Shifted.error72 (q : Shifted f P x g s Γ) (hp : Parent P false)
    (r : BaseReading f P d w) (b₀ : Speed (activeMotor H) k l e)
    (hg : Tuned.Agreement g s t h) (hh : h ≤ 5516) (hf : κ₀ = 65865 ∨ κ₀ = 65000 ∧ h ≤ 1626) (hs : Γ ⊆ t) (hx : ∀ z ∈ Γ, x z 3 = c)
    (hL : Divisor P (includeRaw (Flow.slope H)^2) 2 L)
    (he : ∀ J ∈ L, J.IsPrime → v 3-C c ∉ J)
    (hn : ∀ z ∈ Γ, eval (x z) (includeRaw (Flow.slope H)) = 0) :
    2*(Γ.card:ℚ) ≤ (κ₀:ℚ) * mixed P [tile slots k l e 2,S,tile slots d w ![1,1] 2] := by
  apply slice_error72 (κ₀:=κ₀) hp (box_good ..) (box_good ..) hx q.on hL b₀.square hn he
  intro J hj hd
  have ha : ∀ i, 0 < (![1,1]: Fin 2 → ℕ) i := by intro i;fin_cases i <;> decide
  have hc := r.speed.weaken.mass72 (fun i => .inl (ha i)) hj hd hg hh hf hs (q.agrees.inj72 hg hs)
    (q.reads72 r) (q.live r)
  rw [pow_one] at hc;exact hc
def Core72 (κ₀ : ℕ) (P : Ideal R) (d w k l : ℕ) (e : Fin 2 → ℕ) :=
  (κ₀:ℚ)^2 * mixed P [S,tile slots k l e 2,tile slots k l e 2] +
    (κ₀:ℚ)/2 * mixed P [tile slots k l e 2,S,tile slots d w ![1,1] 2]
theorem Shifted.core72 (q : Shifted f P x g s Γ) (hp : Parent P false)
    (r : BaseReading f P d w) (p : Graph P H)
    (b₀ : Speed (activeMotor H) k l e) (ha : ∀ i, 0 < e i)
    (hg : Tuned.Agreement g s t h) (hh : h ≤ 5516) (hf : κ₀ = 65865 ∨ κ₀ = 65000 ∧ h ≤ 1626) (hs : Γ ⊆ t) (hx : ∀ z ∈ Γ, x z 3 = c)
    (hL : Divisor P (includeRaw (Flow.slope H)^2) 2 L)
    (he : ∀ J ∈ L, J.IsPrime → v 3-C c ∉ J) :
    (Γ.card:ℚ) ≤ Core72 κ₀ P d w k l e := by
  let u z := eval (x z) (includeRaw (Flow.slope H)) = 0
  let Λ := Γ.filter u
  let Λ' := Γ.filter fun z => ¬u z
  have hl : Λ ⊆ Γ := filter_subset _ _
  have hl' : Λ' ⊆ Γ := filter_subset _ _
  have h₁ := (q.weaken hl').main72 hp r p b₀ ha hg hh hf (hl'.trans hs)
    (fun z hz => hx z (hl' hz)) (fun _ hz => (mem_filter.mp hz).2)
  have h₂ := (q.weaken hl).error72 hp r b₀ hg hh hf (hl.trans hs)
    (fun z hz => hx z (hl hz)) hL he (fun _ hz => (mem_filter.mp hz).2)
  have hc : (Λ.card:ℚ) + Λ'.card = Γ.card := by exact_mod_cast card_filter_add_card_filter_not u
  unfold Core72
  linarith only [hc,h₁,h₂]
end Iris71.Geo.Ruling
end
end

section
set_option maxHeartbeats 2900000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {g : Decoders} {w₀ : K} {Γ Γ' : Finset K} {h : ℕ} {P : Ideal R} {F : R} {d : ℕ}
theorem fixed_lift72 (hp : Parent P false) (_hd : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) (hb : 1 ≤ planeB F) (pk : Packet72 g w₀ Γ h) (ht : Span72 h)
    (hd : planeX F < p7000) (hs : Γ' ⊆ Γ) (hz : On g w₀ P Γ') (bad : Finset Ω) :
    ∃ a : Ω, a ∉ bad ∧ ∃ Λ : Finset K, Λ ⊆ Γ' ∧ Γ'.card ≤ Λ.card + 548792*(planeX F)^2 ∧
      ∀ z ∈ Λ, ∃ b : Ω, ![point g w₀ z 0,point g w₀ z 1,point g w₀ z 2,a,b] ∈
        MvPolynomial.zeroLocus Ω P := by
  let H := fromJet (topS F)
  let ok := fun z => aeval (point g w₀ z) H ≠ 0
  let Λ := Γ'.filter ok
  let holes : Finset Ω := Λ.biUnion fun z => (topPoly F (point g w₀ z)).roots.toFinset
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset (bad ∪ holes)
  refine ⟨a,fun h => ha (mem_union_left _ h),Λ,filter_subset ..,?_,?_⟩
  · obtain ⟨hn,hw,hx⟩ := topS_clean q
    have hc := static_plane_count72 pk ht
      (show Γ'.filter (fun z => ¬ok z) ⊆ Γ from (filter_subset ..).trans hs)
      hn hw (fixed_jet _) (hx.trans_lt hd) (fun z h => not_ne_iff.mp (mem_filter.mp h).2)
    have hl : (Γ'.filter fun z => ¬ok z).card ≤ 548792*(planeX F)^2 := by
      exact_mod_cast hc.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hx) _) (by norm_num))
    exact (card_filter_add_card_filter_not ok).symm.trans_le (Nat.add_le_add_left hl _)
  intro z h
  obtain ⟨hu,hm⟩ := mem_filter.mp h
  refine q.free_choice hp hb (hz z hu) ?_
  intro he
  have ht' := (Polynomial.mem_roots (topPoly_ne (F:=F) (ξ:=point g w₀ z) hm)).mpr he
  exact ha (mem_union_right _ (mem_biUnion.mpr ⟨z,h,Multiset.mem_toFinset.mpr ht'⟩))
end Iris71.Geo
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
local notation "v" => MvPolynomial.X
variable {P : Ideal R} {F : R} {Γ t : Finset K} {g : Decoders} {s : K}
variable {d w j h : ℕ} {H f : Raw} {c : Dual.Phase}
theorem regular_graph72 {κ₀ : ℕ} (hf : κ₀ = 65865 ∨ κ₀ = 65000 ∧ h ≤ 1626) (hx₀ : planeX F < p7000) (hp : Parent P false) (hd : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F j) (hy : 1 ≤ planeY F) (hb : 1 ≤ planeB F)
    (p : Graph P H) (l : Lift F H) (r : BaseReading f P d w)
    (hg : Geo.Packet72 g s t h) (ht : Span72 h)
    (hs : Γ ⊆ t) (hz : On g s P Γ)
    (he : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw f)) ≠ 0) :
    (Γ.card:ℚ) ≤ Core72 κ₀ P d w (planeX F) (planeY F) (pins F) + 548792*(planeX F:ℚ)^2 := by
  have hn : includeRaw (Flow.slope H)^2 ∉ P := fun h => p.live (hp.prime.mem_of_pow_mem 2 h)
  obtain ⟨L,hL⟩ := proper_cut (n:=2) hp.prime hn hp.size
  obtain ⟨bad,hbad⟩ := choose_slice L
  obtain ⟨a,ha,Λ,hl,hc,hx⟩ := fixed_lift72 hp hd q hb hg ht hx₀ hs hz bad
  choose! b hb' using hx
  let x (z : K) := ![point g s z 0,point g s z 1,point g s z 2,a,b z]
  have hq : Shifted f P x g s Λ := by
    refine ⟨?_,hb',fun z hm => hz z (hl hm) _ r.main,fun z hm => he z (hl hm)⟩
    intro z hm
    ext i
    fin_cases i <;> rfl
  have hu : ∀ i, 0 < pins F i := by
    intro i
    fin_cases i
    · exact Nat.succ_pos _
    exact hb
  have hl' := hq.core72 hp r p (graph_speed q l hy) hu hg ht.high hf (hl.trans hs)
    (c:=a) (fun _ _ => rfl) hL (hbad a ha)
  refine le_trans ?_ (add_le_add hl' (le_refl _))
  exact_mod_cast hc
end Iris71.Geo.Ruling
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry Atlas71 Atlas71.Multi Flow Iris71.Dual
open Iris71.Height Iris71.Plane Iris71.Link
open scoped Classical
variable {P : Ideal R} {i j d : ℕ} {F : R} {f : JetRing} {axis : Bool}
variable {g u : ℚ}
open Iris71.Certificate.Corridor.Auction

def graphFee72 (k : ℕ) (g u : ℚ) :=
  let z := u/(4*Lines.B)
  10000000*z*(k*g^2 + 4368*z^2 + 358*(g*z))

def Accurate72 (κ₀ k : ℕ) := (κ₀ = 65865 ∧ k = 217500) ∨ (κ₀ = 65000 ∧ k = 215494)
variable {κ₀ k : ℕ}

theorem comparison72 (t : Accurate72 κ₀ k) (hg : 0 ≤ g) (hu : 1/2 ≤ u) :
    (κ₀:ℚ)^2*(4*(3/4*u*(g/a θ)^2)) +
    (κ₀:ℚ)/2*(8*g*u^2*(1/(θ*c θ)+1/(2*a θ*c θ))+4*g^2/θ) +
    65866/4*(16*u^3/V^2) ≤ graphFee72 k g u := by
  have hi := (show (0:ℚ) ≤ 1/2 by norm_num).trans hu
  have h₁ := mul_le_mul_of_nonneg_right hu (sq_nonneg g)
  have h₂ := mul_nonneg hi (sq_nonneg (u-g))
  have h₃ := mul_nonneg hi (sq_nonneg g)
  have h₄ := pow_nonneg hi 3
  rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [graphFee72,Lines.B,a,c,V,θ] <;>
    linarith only [h₁,h₂,h₃,h₄,sq_nonneg g]
theorem graph_price_limit72 (t : Accurate72 κ₀ k) (hp : Parent P axis) (hv : dim (planeIdeal P) = 3)
    (p : PlaneLaw P F d) (q : JetLaw P f i j) (hb : 1 ≤ planeB F) (hw : 1 ≤ depth f) :
    Core72 κ₀ P (2*extent f) (2*depth f) (planeX F) (planeY F) (pins F) +
      65866/4 * mixed (jetIdeal P) [stage (extent f) (depth f),stage (extent f) (depth f)] ≤
      graphFee72 k (degreeG P) (degreeI P) := by
  have h₀ := plane_base hp hv p
  have hu : 1/2 ≤ degreeI P := by
    have hl : (1:ℚ) ≤ planeB F := by exact_mod_cast hb
    norm_num [a,θ] at h₀
    linarith only [hl,h₀]
  have hi : 0 < degreeI P := lt_of_lt_of_le (by norm_num) hu
  have hg : 0 ≤ degreeG P := ((Nat.cast_nonneg _).trans
    (Dual.slope.le_fee (Nat.cast_le.mpr p.xy))).trans (p.fee_le hp.size)
  have hD := diagonal hp hv p
  have hC := ruling_cross hp hv p q hi
  have hS := depth_stage q hi hw
  unfold Core72 extent
  unfold extent at hC
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    ((div_le_iff₀' (show (0:ℚ) < 4 by norm_num)).mp hD) (by positivity))
    (mul_le_mul_of_nonneg_left hC (by positivity)))
    (mul_le_mul_of_nonneg_left hS (by positivity))).trans (comparison72 t hg hu)
end Iris71.Geo.Ruling
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {P : Ideal R} {F : R} {Γ t : Finset K} {g : Decoders} {s : K}
variable {d w j h : ℕ} {H : Raw} {c : Phase}
theorem graph_count72 {κ₀ k : ℕ} (t₀ : Accurate72 κ₀ k) (hf : κ₀ = 65865 ∨ κ₀ = 65000 ∧ h ≤ 1626) (hx₀ : planeX F < p7000) (hp : Parent P false) (hd : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F j) (hy : 1 ≤ planeY F) (hb : 1 ≤ planeB F)
    (p : Graph P H) (l : Lift F H) (hi : 0 < degreeI P) (hl : degreeI P ≤ 19000)
    (hg : Geo.Packet72 g s t h) (ht : Span72 h)
    (hs : Γ ⊆ t) (hz : On g s P Γ) :
    (Γ.card:ℚ) ≤ graphFee72 k (degreeG P) (degreeI P) +
      (Flow.curveLoss (degreeG P) + (degreeI P/Link.c θ)^2) := by
  obtain ⟨f,i,k,A,r,he⟩ := graph_jet_exists hp p
  have hx := last_positive r q hb
  have hw := depth_live hx
  have hc := static_live r hi hl
  have hu := (static_partial r hx hc).1
  have ha := static_reads r he hw hu
  let test z := aeval (point g s z) (pderiv 2 (includeRaw A)) = 0
  let U := Γ.filter test
  let V := Γ.filter (fun z => ¬test z)
  have hU : U ⊆ Γ := filter_subset _ _
  have hV : V ⊆ Γ := filter_subset _ _
  have hn : ∀ z ∈ U, jets g s z ∈ zeroLocus Ω (jetIdeal P) := by
    intro z h m hm
    rw [←partials_eval]
    exact hz z (hU h) _ hm
  have h₁ := Tuned.singular_price (J:=jetIdeal P) hw (show depth f ≤ extent f from le_max_right ..) he (static_bound he)
    (hp.prime.comap fromJet) (show dim (jetIdeal P) = 2 from hp.jets)
    r.equation hu hc hg ht.high (hU.trans hs) hn (fun _ h => (mem_filter.mp h).2)
  have h₂ := regular_graph72 hf hx₀ hp hd q hy hb p l ha hg ht (hV.trans hs)
    (fun _ h => hz _ (hV h)) (fun _ h => (mem_filter.mp h).2)
  have h₃ := graph_price_limit72 t₀ hp hd q r hb hw
  have h₄ := pow_le_pow_left₀ (Nat.cast_nonneg _) (jet_size r hi) 2
  have h₅ := pow_le_pow_left₀ (Nat.cast_nonneg _) (plane_caps hp.size q).1 2
  have h₆ : (Γ.card:ℚ) = U.card + (V.card:ℚ) := by
    exact_mod_cast (card_filter_add_card_filter_not test).symm
  rw [Flow.curveLoss]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,sq_nonneg (planeX F:ℚ)]
end Iris71.Geo.Ruling
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical
variable {x : Fin 5 → Ω} {a : Fin 5 → BaseField} {H : Raw} {M : Motor}
variable {y : Polynomial L} {i : ℕ} {g : Decoders} {s z : K}
local notation "ι" => algebraMap (Polynomial L) BaseField
local notation "j" => algebraMap BaseField Ω
theorem sample72 (hx : x 0 = j (ι y)) (hr : M.Regular)
    (hs : ∀ f, read x f = 0 → read x (M.turn f) = 0) (hi : i ≤ 136587) :
    read x (M.num i) = read x M.B ^ i * j (ι (Polynomial.hasseDeriv i y)) := by
  induction i with
  | zero => rw [Motor.num,read_X,hx,pow_zero,one_mul,Polynomial.hasseDeriv_zero];rfl
  | succ i ih =>
    have hv := ih (by omega)
    have he := hs (M.num i-M.B^i*C (ι (Polynomial.hasseDeriv i y)))
      (by rw [map_sub,map_mul,map_pow,read_C,hv,sub_self])
    rw [M.turn_sub,M.turn_mul,M.turn_pow,show M.turn M.B = _ from hr,
      turn_C,Motor.hasse_step,map_sub,sub_eq_zero] at he
    rw [Motor.num,map_mul,read_C,map_sub,he]
    simp only [map_mul,map_add,map_pow,read_C,hv]
    have hv' : j (↑(i+1:ℕ):BaseField) ≠ 0 := fun h => Motor.succ_ne72 hi ((j).injective (h.trans (map_zero _).symm))
    apply mul_left_cancel₀ hv'
    rw [←mul_assoc,←map_mul,mul_inv_cancel₀ (Motor.succ_ne72 hi),map_one,one_mul]
    cases i with
    | zero => simp
    | succ i =>
      simp only [Nat.add_sub_cancel,Nat.cast_succ,pow_succ,map_add,map_one,map_natCast]
      ring
end Iris71.Geo.Pin
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical
variable {x : Fin 5 → Ω} {a : Fin 5 → BaseField} {H : Raw} {M : Motor}
variable {y : Polynomial L} {i : ℕ} {g : Decoders} {s z : K}
local notation "ι" => algebraMap (Polynomial L) BaseField
local notation "j" => algebraMap BaseField Ω
theorem lift_sample72 {u : BaseField} {b : Ω} {P : Ideal R}
    (p : Graph P H) (hu : dX u = 0)
    (hz : lifted g s z u b ∈ zeroLocus Ω P)
    (ht : read (lifted g s z u b) (pderiv 4 H) ≠ 0) (hi : i ≤ 136587) :
    eval (lifted g s z u b) (includeRaw ((activeMotor H).num i)) =
      eval (lifted g s z u b) (includeRaw (activeMotor H).B) ^ i *
      Tuned.embed (Polynomial.hasseDeriv i (g z)) := by
  have hh (A : Raw) (h : includeRaw A ∈ P) : read (lifted g s z u b) A = 0 :=
    by rw [read,RingHom.comp_apply,←aeval_eq_eval];exact hz _ h
  have hs := (lift_input hu g s z b).stable p.free (hh _ p.main) (hh _ p.law) ht
  have hr := sample72 (x:=lifted g s z u b) (y:=liftPoly (g z)) rfl (active_regular p.free) hs hi
  rw [liftPoly,Polynomial.hasseDeriv_map] at hr
  exact hr
end Iris71.Geo.Pin
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling Finset
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open scoped Classical
variable {P : Ideal R} {Γ t : Finset K} {F : R} {i h : ℕ} {g : Decoders} {s : K} {c : Dual.Phase}
local notation "ι" => algebraMap (Polynomial L) BaseField
local notation "j" => algebraMap BaseField Ω
theorem pin_above72 (hp : Parent P false) (q : PlaneLaw P F i)
    (hx : planeX F < p7000) (hb : 1 ≤ planeB F) (hg : Geo.Packet72 g s t h)
    (ht : Span72 h) (hs : Γ ⊆ t) (hz : On g s P Γ) (bad : Finset Ω) :
    ∃ u : BaseField, dX u = 0 ∧ j u ∉ bad ∧ ∃ Λ : Finset K, Λ ⊆ Γ ∧
      Γ.card ≤ Λ.card + 548792*(planeX F)^2 ∧
      ∀ z ∈ Λ, ∃ b : Ω, lifted g s z u b ∈ zeroLocus Ω P := by
  let ok : K → Prop := fun z => aeval (point g s z) (fromJet (topS F)) ≠ 0
  let Λ := Γ.filter ok
  let holes := Λ.biUnion fun z => (topPoly F (point g s z)).roots.toFinset
  obtain ⟨u,hu,ha⟩ := constants (bad ∪ holes)
  refine ⟨u,hu,fun h => ha (mem_union_left _ h),Λ,filter_subset ..,?_,?_⟩
  · obtain ⟨hn,hw,hx'⟩ := topS_clean q
    have hc := static_plane_count72 hg ht
      (show Γ.filter (fun z => ¬ok z) ⊆ t from (filter_subset ..).trans hs)
      hn hw (fixed_jet _) (hx'.trans_lt hx) (fun z h => not_ne_iff.mp (mem_filter.mp h).2)
    have hl : (Γ.filter fun z => ¬ok z).card ≤ 548792*(planeX F)^2 := by
      exact_mod_cast hc.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hx') _) (by norm_num))
    exact (card_filter_add_card_filter_not ok).symm.trans_le (Nat.add_le_add_left hl _)
  intro z h
  obtain ⟨h',hm⟩ := mem_filter.mp h
  simp only [lifted_point]
  refine q.free_choice hp hb (hz z h') ?_
  intro he
  have ht' := (Polynomial.mem_roots (topPoly_ne (F:=F) (ξ:=point g s z) hm)).mpr he
  exact ha (mem_union_right _ (mem_biUnion.mpr ⟨z,h,Multiset.mem_toFinset.mpr ht'⟩))
end Iris71.Geo.Pin
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {Γ t : Finset K} {F : R} {i h : ℕ} {x : K → Fin 5 → Ω}
variable {g : Decoders} {s : K} {c : Dual.Phase} {D : System} {M : ℚ}
local notation "B₁" => frame 1 1
theorem curve_bound72 (hp : P.IsPrime) (hd : dim P = 1) (hD : Good D) (ha : Ample D)
    (hg : Geo.Packet72 g s t h) (ht : Span72 h) (hs : Γ ⊆ t)
    (hx : Agrees x g s Γ) (hz : ∀ z ∈ Γ, x z ∈ zeroLocus Ω P)
    (hm : mixed P [B₁] ≤ M) (hM : M < p7000) :
    (Γ.card:ℚ) ≤ (548792*M)*mixed P [B₁] + mixed P [D] := by
  have h₀ := one_price hp hd hD ha
  have h₁ := mixed_nonneg (proper1 (frame_good 1 1)) hd.le
  by_cases hu : Nonconstant P 0
  · obtain ⟨f,hf,he,hl⟩ := pair_equation hp hd (Or.inl hu)
    have h₂ : planeX (fromPair f) < p7000 := Nat.cast_lt (α:=ℚ) |>.mp (hl.trans_lt (hm.trans_lt hM))
    have hh := static_plane_count72 hg ht hs hf (pair_excludes f 2 le_rfl)
      ⟨pair_excludes f 3 (by decide),pair_excludes f 4 (by decide)⟩ h₂ (fun z h => by
        rw [pair_match hx h];exact hz z h _ he)
    apply hh.trans
    rw [mul_assoc 548792 M,sq]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (mul_le_mul (hl.trans hm) hl (Nat.cast_nonneg _) (h₁.trans hm)) (by norm_num))
      ((by norm_num : (0:ℚ) ≤ 1).trans h₀)
  obtain ⟨a,hv⟩ := not_forall_not.mp hu
  have he (z) (h : z ∈ Γ) : point g s z 0 = a := by
    have hh := hz z h _ hv
    rw [map_sub,aeval_X,aeval_C,sub_eq_zero,Algebra.algebraMap_self_apply] at hh
    exact (show x z 0 = point g s z 0 from congrFun (hx z h) 0).symm.trans hh
  obtain ⟨r,B,V,Y₀,b,q,_⟩ := hg
  have hc : Γ.card ≤ 1 := Finset.card_le_one.mpr fun z h y hy =>
    q.inj (hs h) (hs hy) (Tuned.embed_injective ((he z h).trans (he y hy).symm))
  exact (show (Γ.card:ℚ) ≤ 1 by exact_mod_cast hc).trans
    (le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg (by norm_num) (h₁.trans hm)) h₁) h₀)
end Iris71.Geo.Pin
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {Γ t : Finset K} {F : R} {i h : ℕ} {x : K → Fin 5 → Ω}
variable {g : Decoders} {s : K} {c : Dual.Phase} {D : System} {M : ℚ}
local notation "B₁" => frame 1 1
variable {L : List (Ideal R)} {A : System} {u : Ω}
theorem exceptional72 (hp : Parent P false) (hF : F ∉ P) (hL : Divisor P F 2 L)
    (hA : Good A) (hf : F ∈ A) (hD : Good D) (ha : Ample D) (hM : M < p7000)
    (hm : mixed P [A,S,B₁] ≤ M)
    (hk : ∀ J ∈ L, J.IsPrime → MvPolynomial.X 3-C u ∉ J)
    (hg : Geo.Packet72 g s t h) (ht : Span72 h) (hs : Γ ⊆ t)
    (hx : Agrees x g s Γ) (hz : ∀ z ∈ Γ, x z ∈ zeroLocus Ω P)
    (hu : ∀ z ∈ Γ, x z 3 = u) (he : ∀ z ∈ Γ, aeval (x z) F = 0) :
    (Γ.card:ℚ) ≤ 548792*M^2 + mixed P [A,S,D] := by
  have hl := (proper1 (frame_good 1 1)).cons S_good
  have hr := (proper1 hD).cons S_good
  have hn := (mixed_nonneg (hl.cons hA) hp.size.le).trans hm
  have hb : 0 ≤ 548792 * M := mul_nonneg (by norm_num) hn
  refine le_trans ?_ (add_le_add (show 548792*M*mixed P [A,S,B₁] ≤ 548792*M^2 by
    rw [sq,←mul_assoc];exact mul_le_mul_of_nonneg_left hm hb) (le_refl _))
  apply slice_list hp.prime hp.size hF hL hA hf hl rfl hr rfl hb hm hz he
  intro J hj hJ hd hm' Λ hs' hz'
  obtain ⟨K',hk'⟩ := proper_cut (n:=1) hJ (hk J hj hJ) hd
  have hv (z) (h : z ∈ Λ) : aeval (x z) (MvPolynomial.X 3-C u) = 0 := by
    rw [map_sub,aeval_X,aeval_C,Algebra.algebraMap_self_apply,hu z (hs' h),sub_self]
  apply slice_list hJ hd (hk J hj hJ) hk' S_good (slicing_mem u)
    (proper1 (frame_good 1 1)) rfl (proper1 hD) rfl hb hm' hz' hv
  intro W _ hw hd' hh Λ' hΛ' he'
  exact curve_bound72 hw hd' hD ha hg ht (hΛ'.trans (hs'.trans hs))
    (fun _ h => hx _ (hs' (hΛ' h))) he' hh hM
end Iris71.Geo.Pin
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {Γ t : Finset K} {F : R} {i h : ℕ} {x : K → Fin 5 → Ω}
variable {g : Decoders} {s : K} {c : Dual.Phase} {D : System} {M : ℚ}
local notation "B₁" => frame 1 1
variable {L : List (Ideal R)} {A : System} {u : Ω}
variable {d : ℕ} {H : Raw}
variable {r : BaseField} {b : K → Ω} {Q : R}
local notation "j" => algebraMap BaseField Ω
theorem main_rate72 (hp : Parent P false) (q : PlaneLaw P F d) (v : InGraph P F H)
    (hy : 0 < planeY F) (hb : 0 < planeB F) (hr : dX r = 0)
    (hg : Geo.Packet72 g s t h) (ht : Span72 h) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, lifted g s z r (b z) ∈ zeroLocus Ω P)
    (h₀ : ∀ z ∈ Γ, read (lifted g s z r (b z)) (pderiv 4 H) ≠ 0)
    (h₁ : ∀ z ∈ Γ, read (lifted g s z r (b z)) (Flow.slope H) ≠ 0) :
    (Γ.card:ℚ) ≤ 65865^2*mixed P [S,screen F,screen F] := by
  have ha (i : Fin 2) : 0 < pins F i := by
    fin_cases i
    · exact Nat.succ_pos _
    exact hb
  apply slice_main72 (κ₀:=65865) hp (screen_good F) (c:=j r) (fun _ _ => rfl) hz
  intro J hJ hd
  exact (graph_speed q v.lift hy).mass72 (κ₀:=65865) (fun i => .inl (ha i)) hJ hd hg ht.high (Or.inl rfl) hs
    ((agrees g s r b Γ).inj72 hg hs) (fun z h i hi => lift_sample72 v.graph hr (hz z h) (h₀ z h) hi) h₁
theorem exception_rate72 (hp : Parent P false) (hv : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) (v : InGraph P F H) (hy : 0 < planeY F) (hb : 0 < planeB F)
    (hM : 2*planeX F*(planeB F:ℚ) < p7000)
    (hQ : Q ∉ P) (hL : Divisor P Q 2 L) (hf : Q ∈ testBox F)
    (hk : ∀ J ∈ L, J.IsPrime → MvPolynomial.X 3-C (j r) ∉ J)
    (hg : Geo.Packet72 g s t h) (ht : Span72 h) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, lifted g s z r (b z) ∈ zeroLocus Ω P)
    (he : ∀ z ∈ Γ, aeval (lifted g s z r (b z)) Q = 0) :
    (Γ.card:ℚ) ≤ 548792*(2*planeX F*(planeB F:ℚ))^2 + mixed P [S,screen F,screen F] := by
  have hD := screen_good F
  apply (exceptional72 hp hQ hL (test_good F) hf hD (screen_ample q hy hb) hM
    (test_weight hp hv q (graph_one hp q v hy)).le hk hg ht hs (agrees g s r b Γ) hz
    (fun _ _ => rfl) he).trans
  rw [three_swap hp.size S_good hD hD]
  exact add_le_add le_rfl (mixed_mono ((proper1 hD).cons S_good) hp.size.le (test_good F) hD (test_le q))
end Iris71.Geo.Pin
end
end
section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Koala73.Geometry MvPolynomial Flow Ruling Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {P : Ideal R} {Γ t : Finset K} {F : R} {i h : ℕ} {x : K → Fin 5 → Ω}
variable {g : Decoders} {s : K} {c : Dual.Phase} {D : System} {M : ℚ}
local notation "B₁" => frame 1 1
variable {L : List (Ideal R)} {A : System} {u : Ω}
variable {d : ℕ} {H : Raw}
variable {r : BaseField} {b : K → Ω} {Q : R}
local notation "j" => algebraMap BaseField Ω
def pinPrice72 (F : R) (P : Ideal R) :=
  (65865^2+2)*mixed P [S,screen F,screen F] + 2*548792*(2*planeX F*(planeB F:ℚ))^2
theorem slice_price72 (hp : Parent P false) (hv : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) (v : InGraph P F H) (hy : 0 < planeY F) (hb : 0 < planeB F)
    (hM : 2*planeX F*(planeB F:ℚ) < p7000)
    (hg : Geo.Packet72 g s t h) (ht : Span72 h) (hs : Γ ⊆ t) (hz : On g s P Γ) :
    (Γ.card:ℚ) ≤ pinPrice72 F P + 548792*(planeX F:ℚ)^2 := by
  have hx := hy.trans_le q.xy
  have h' : 2*planeX F*planeB F < p7000 := by exact_mod_cast hM
  have hl := (Nat.le_mul_of_pos_left (planeB F) (show 0 < 2*planeX F by omega)).trans_lt h'
  have hl' := (Nat.le_mul_of_pos_right _ hb).trans_lt h'
  have hQ := pure_last q v hb hl
  obtain ⟨L₁,hL₁⟩ := proper_cut (n:=2) hp.prime hQ hp.size
  obtain ⟨L₂,hL₂⟩ := proper_cut (n:=2) hp.prime v.graph.live hp.size
  obtain ⟨bad,hbad⟩ := choose_slice (L₁++L₂)
  obtain ⟨u,hu,hu',Λ,hl₀,hc,hζ⟩ := pin_above72 hp q (by omega) hb hg ht hs hz bad
  choose! b hb' using hζ
  let p z := read (lifted g s z u (b z)) (pderiv 4 H) = 0
  let e z := read (lifted g s z u (b z)) (Flow.slope H) = 0
  let Λ' := Λ.filter fun z => ¬p z
  let E₁ := Λ.filter p
  let E₂ := Λ'.filter e
  let U := Λ'.filter fun z => ¬e z
  have ha : E₁ ⊆ Λ := filter_subset _ _
  have hk : Λ' ⊆ Λ := filter_subset _ _
  have ha' : E₂ ⊆ Λ' := filter_subset _ _
  have he : U ⊆ Λ' := filter_subset _ _
  have hs' := hl₀.trans hs
  have hh₁ := exception_rate72 hp hv q v hy hb hM hQ hL₁ (test_partial q v.lift 4)
    (fun J hj => hbad (j u) hu' J (List.mem_append_left L₂ hj))
    hg ht (ha.trans hs') (b:=b) (fun z h => hb' z (ha h)) (by
      intro z h;rw [aeval_eq_eval];exact (mem_filter.mp h).2)
  have hh₂ := exception_rate72 hp hv q v hy hb hM v.graph.live hL₂ (test_slope q v.lift)
    (fun J hj => hbad (j u) hu' J (List.mem_append_right L₁ hj))
    hg ht (ha'.trans (hk.trans hs')) (b:=b) (fun z h => hb' z (hk (ha' h))) (by
      intro z h;rw [aeval_eq_eval];exact (mem_filter.mp h).2)
  have hm := main_rate72 hp q v hy hb hu hg ht (he.trans (hk.trans hs')) (b:=b)
    (fun z h => hb' z (hk (he h))) (fun _ h => (mem_filter.mp (he h)).2) (fun _ h => (mem_filter.mp h).2)
  have h₁ : (Λ.card:ℚ) = E₁.card + (Λ'.card:ℚ) := by
    exact_mod_cast (card_filter_add_card_filter_not p).symm
  have h₂ : (Λ'.card:ℚ) = E₂.card + (U.card:ℚ) := by
    exact_mod_cast (card_filter_add_card_filter_not e).symm
  have h₃ : (Γ.card:ℚ) ≤ Λ.card + 548792*(planeX F:ℚ)^2 := by exact_mod_cast hc
  unfold pinPrice72
  linarith only [h₁,h₂,h₃,hh₁,hh₂,hm]
end Iris71.Geo.Pin
end
end
/- IrisPinClear -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pin
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {P : Ideal R} {c : Phase} {z : Entry} {E : ℚ} {F : R} {d : ℕ} {H : Raw}
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {A₀ : Catalog}
variable {ι κ : Type} {I : Finset ι} {D : Finset κ} {sh : ι → Sheet} {cv : κ → Curve}
variable {axis : Bool}
theorem pin_cap72 (hp : Parent P false) (hv : dim (planeIdeal P) = 3)
    (q : PlaneLaw P F d) (v : InGraph P F H)
    (hy : planeY F = 1) (hx : planeX F ≤ 5) (hb : (planeB F:ℚ) ≤ 15907) :
    pinPrice72 F P ≤ 4400000000000*degreeI P := by
  have hG := G_cap_tight hp q v hy hx
  have h₁ := plane_base hp hv q
  -- Here the graph has degree one. Keep the exact second depth in
  -- the diagonal identity to preserve its linear dependence on depthM.
  have hn : depthN P = 1 := by rw [depth_value q,graph_one hp q v hy.ge,hy]; norm_num
  have hm : depthM P ≤ 71/10 := by
    have he := graph_fee hp.size
    rw [hn] at he
    norm_num [Plane.fee,θ] at he
    linarith only [he,hG]
  have ht : (planeX F:ℚ) ≤ 5 := by exact_mod_cast hx
  have h₂ := pair_diagonal hp q.xy (pins F)
  rw [hy,hn,show pins F 1 = planeB F from rfl] at h₂
  have hi := changeI hp
  have hX := changeX_nn hp.size
  have hY := changeY_nn hp.size
  have hbX := changeX_bound hp hv q
  have hw := mul_le_mul_of_nonneg_right ht hX
  have hmB := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℚ) (planeB F))
  have hxB := mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℚ) (planeB F))
  have h₃ : (2*planeX F*(planeB F:ℚ))^2 ≤ 100*(15907*planeB F) := by
    have hu : 2*planeX F*(planeB F:ℚ) ≤ 10*planeB F := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast (show 2*planeX F ≤ 10 by omega)
    linarith only [pow_le_pow_left₀ (by positivity) hu 2,
      mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (planeB F))]
  unfold pinPrice72 screen
  rw [hy]
  norm_num [Plane.a,Link.c,θ] at h₁ h₂ hi
  linarith only [h₁,h₂,h₃,hi,hX,hY,hbX,hw,hmB,hxB]
end Iris71.Geo.Pin
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {σ : Type} [Finite σ]
local notation "A" => MvPolynomial σ Ω
variable {x : K → σ → Ω} {P J : Ideal (MvPolynomial σ Ω)}
variable {n h : ℕ} {B : MvPolynomial σ Ω} {G : ℕ → MvPolynomial σ Ω} {t u : Finset K}
variable {D : Submodule Ω (MvPolynomial σ Ω)} {s : K} {g : Decoders}
theorem Ladder.totalTight (q : Ladder P D B G)
    (hg : Agreement g s t h) (hd : h ≤ 1626) (hs : u ⊆ t)
    (hc : Reads x g u B G 136587) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hi : Set.InjOn x ↑u) (hp : J.IsPrime) (hle : P ≤ J) (hdim : dim J = n)
    (hon : ∀ z ∈ u, x z ∈ zeroLocus Ω J) :
    (u.card:ℚ) ≤ 65000^n * mixed J (List.replicate n D) := by
  refine le_trans ?_ (q.mass_boundTight hg hd hs hc hb hi hp hle hdim)
  calc
    (u.card:ℚ) = ∑ _z ∈ u, (1:ℚ) := by simp
    _ ≤ mass x u n J := Finset.sum_le_sum (fun z hz => probe_lower hp hdim (hon z hz))
end Iris71.Geo.Ruling.Tuned
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {σ ι : Type} [Fintype σ] [Fintype ι]
local notation "A" => MvPolynomial σ Ω
variable {P J : Ideal (MvPolynomial σ Ω)} {B U : MvPolynomial σ Ω}
variable {G : ℕ → MvPolynomial σ Ω} {d w n h : ℕ}
variable {a : ι → ℕ} {E : (Fin 3 ⊕ ι) ≃ σ}
variable {x : K → σ → Ω} {t u : Finset K} {s : K} {g : Decoders}
theorem Coverage.priceTight (q : Coverage P E d w a) (hw : w ≤ d)
    (hB : B ∈ tile E d w a 1) (hG : ∀ l ≤ 136587, G l ∈ tile E d w a (5+l))
    (hg : Agreement g s t h) (hd : h ≤ 1626) (hs : u ⊆ t)
    (hc : Reads x g u B G 136587) (hb : ∀ z ∈ u, eval (x z) B ≠ 0)
    (hi : Set.InjOn x ↑u) (hp : J.IsPrime) (hle : P ≤ J) (hdim : dim J = n)
    (hon : ∀ z ∈ u, x z ∈ zeroLocus Ω J) :
    (u.card:ℚ) ≤ 65000^n * mixed J (List.replicate n (tile E d w a 2)) :=
  (q.ladder hw hB hG).totalTight hg hd hs hc hb hi hp hle hdim hon
end Iris71.Geo.Ruling.Tuned
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling.Tuned
open Koala73.Geometry MvPolynomial Finset Flow Atlas71
open Atlas71.Multi (mixed)
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
local notation "v" => MvPolynomial.X
variable {H : Raw} {d w n h : ℕ} {M : Motor}
variable {J : Ideal JetRing} {g : Decoders} {s : K} {t Γ : Finset K} {F : R}
theorem jet_priceTight (q : Speed M d w ![0,0]) (hp : J.IsPrime) (hn : dim J = n)
    (hg : Agreement g s t h) (hh : h ≤ 1626) (hs : Γ ⊆ t)
    (hon : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (hc : Reads (point g s) g Γ (includeRaw M.B) (fun i => includeRaw (M.num i)) 136587)
    (hb : ∀ z ∈ Γ, eval (point g s z) (includeRaw M.B) ≠ 0) :
    (Γ.card:ℚ) ≤ 65000^n * mixed J (List.replicate n (tile threeSlots d w (fun _ => 0) 2)) := by
  obtain ⟨A,hA,ha⟩ := pull_jet q.tile_B
  choose G hG hg' using fun i => pull_jet (q.tile_G i)
  have he : Coverage J threeSlots d w (fun _ => 0) :=
    Coverage.of_coordinates q.positive (q.positive.trans q.range) (fun i => Fin.elim0 i)
  refine he.priceTight q.range hA (fun i _ => hG i) hg hh hs ?_ ?_
    (jets_inj hg hs) hp le_rfl hn hon
  · intro z hz i hi
    rw [jets_eval,jets_eval,hg',ha];exact hc z hz i hi
  intro z hz
  rw [jets_eval,ha];exact hb z hz
theorem static_priceTight (hw : 1 ≤ w) (hd : w ≤ d)
    (hF : includeRaw H ∈ boxSpace slots Ω d w ![0,0]) (hp : J.IsPrime) (hn : dim J = n)
    (hg : Agreement g s t h) (hh : h ≤ 1626) (hs : Γ ⊆ t)
    (hon : ∀ z ∈ Γ, jets g s z ∈ zeroLocus Ω J)
    (hz : ∀ z ∈ Γ, aeval (point g s z) (includeRaw H) = 0)
    (hb : ∀ z ∈ Γ, aeval (point g s z) (pderiv 2 (includeRaw H)) ≠ 0) :
    (Γ.card:ℚ) ≤ 65000^n *
      mixed J (List.replicate n (tile threeSlots (2*d) (2*w) (fun _ => 0) 2)) := by
  have he : ∀ z ∈ Γ, eval (point g s z) (includeRaw (implicitMotor H).B) ≠ 0 :=
    fun z hz => (implicit_sep _).mpr (hb z hz)
  have hq := implicit_speed (bound_raw.mpr hF) hw hd
  have h₂ : (fun i => 2 * (![0,0] : Fin 2 → ℕ) i) = ![0,0] := by
    ext i;fin_cases i <;> simp
  rw [h₂] at hq
  exact jet_priceTight hq hp hn hg hh hs hon (implicit_reads72 hz he) he
end Iris71.Geo.Ruling.Tuned
end
end
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Ruling
open Koala73.Geometry MvPolynomial Finset Atlas71 Atlas71.Multi Flow Iris71.Dual
open Atlas71.Physical (threeSlots)
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices
open scoped Classical
variable {H : Raw} {f : JetRing} {g : Decoders} {s : K} {t Γ : Finset K}
variable {J : Ideal JetRing} {d w h : ℕ}
variable {c : Phase} {P : Ideal R} {i j : ℕ}
namespace Tuned
variable {κ₀ : ℕ}
def staticCoeff72 (κ₀ : ℕ) : ℚ := (4*(2*(κ₀:ℚ))^2+400520)/Dual.V^2
theorem large_num72 (hκ : κ₀ = 65865 ∨ κ₀ = 65000) {b x y u v : ℚ}
    (hb : 1 ≤ b) (he : Link.c θ*b ≤ x)
    (hk : y ≤ 16*x^3/Dual.V^2)
    (hi : u ≤ 65866/4*y+b^2) (hj : v ≤ (κ₀:ℚ)^2*y) :
    u + v ≤ staticCoeff72 κ₀*x^3 := by
  have hh := pow_le_pow_left₀ (mul_nonneg (Link.c_pos Dual.slope).le
    (zero_le_one.trans hb)) he 3
  have hx : b^2 ≤ b^3 := by nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg b)]
  rcases hκ with rfl|rfl <;> norm_num [staticCoeff72,Link.c,θ,Dual.V] at hh hk hi hj ⊢ <;>
    linarith only [hi,hj,hk,hh,hx,sq_nonneg b]
theorem physical_surface72 (hκ : κ₀ = 65865 ∨ κ₀ = 65000 ∧ h ≤ 1626) (he : includeRaw H = fromJet f)
    (hp : J.IsPrime) (hd : dim J = 2) (hq : J = Ideal.span {f})
    (hw : 0 < degreeOf 2 f) (hl : staticFee slots (fromJet f) ≤ 247000)
    (pk : Agreement g s t h) (hh : h ≤ 5516) (hs : Γ ⊆ t)
    (hz : ∀ z ∈ Γ, aeval (point g s z) (fromJet f) = 0) :
    (Γ.card:ℚ) ≤ staticCoeff72 κ₀*staticFee slots (fromJet f)^3 := by
  let test z := aeval (point g s z) (pderiv 2 (includeRaw H)) = 0
  let U := Γ.filter test
  let W := Γ.filter fun z => ¬test z
  have hU : U ⊆ Γ := filter_subset _ _
  have hW : W ⊆ Γ := filter_subset _ _
  have hon (z : K) (hm : z ∈ Γ) : jets g s z ∈ zeroLocus Ω J := by
    intro p h
    rw [hq,Ideal.mem_span_singleton] at h
    obtain ⟨r,rfl⟩ := h
    rw [map_mul,←partials_eval,hz z hm,zero_mul]
  have hw' := depth_live hw
  have he' : depth f ≤ extent f := le_max_right ..
  have hc := static_limit hl
  have hn := partial_free hw hc
  have hl₀ := singular_price hw' he' he (static_bound he) hp hd hq (hq.symm ▸ hn) hc
    pk hh (hU.trans hs) (fun z h => hon z (hU h)) (fun z h => (mem_filter.mp h).2)
  have hl₁ : (W.card:ℚ) ≤ (κ₀:ℚ)^2 * mixed J [stage (extent f) (depth f),stage (extent f) (depth f)] := by
    rcases hκ with rfl|⟨rfl,hr⟩
    · exact static_price hw' he' (bound_raw.mp (static_bound he)) hp hd pk hh (hW.trans hs)
        (fun z h => hon z (hW h)) (fun z h => by rw [he,hz z (hW h)])
        (fun z h => (mem_filter.mp h).2)
    exact static_priceTight hw' he' (bound_raw.mp (static_bound he)) hp hd pk hr (hW.trans hs)
        (fun z h => hon z (hW h)) (fun z h => by rw [he,hz z (hW h)])
        (fun z h => (mem_filter.mp h).2)
  have hk := large_stage hw
  rw [←hq] at hk
  have hb : (1:ℚ) ≤ f.totalDegree := by
    exact_mod_cast (show 1 ≤ f.totalDegree from hw.trans_le (degreeOf_le_totalDegree ..))
  refine le_trans (le_of_eq ?_) (large_num72 (hκ.imp_right And.left) hb (static_width_bound f) hk hl₀ hl₁)
  exact_mod_cast (card_filter_add_card_filter_not test).symm
theorem large_static72 (hκ : κ₀ = 65865 ∨ κ₀ = 65000 ∧ h ≤ 1626) (hp : Parent P false) (q : JetLaw P f i j) (he : includeRaw H = fromJet f)
    (hw : 0 < degreeOf 2 f) (hl : staticFee slots (fromJet f) ≤ 247000)
    (pk : Agreement g s t h) (hh : h ≤ 5516) (hs : Γ ⊆ t)
    (hz : On g s P Γ) :
    (Γ.card:ℚ) ≤ staticCoeff72 κ₀*staticFee slots (fromJet f)^3 :=
  physical_surface72 hκ he (hp.prime.comap fromJet) (show dim (jetIdeal P) = 2 from hp.jets)
    q.equation hw hl pk hh hs (fun z h => hz z h _ q.mem)
end Tuned
end Iris71.Geo.Ruling
end
end
/- IrisLinkSleep -/
section
namespace Iris71.Dual
open Link Plane Census
open Iris71.Geo.Ruling.Tuned
open Iris71.Certificate.Corridor.Auction
def Entry.reverse72 (z : Entry) := 4*Lines.A*(z.J-z.G/2)
structure Loose72 (z : Entry) : Prop where
  degree : 0 ≤ z.G
  samples : 0 ≤ z.N
  reverseHalf : z.G/2 ≤ z.J
theorem Loose72.R_nn {z : Entry} (h : Loose72 z) : 0 ≤ z.reverse72 :=
  mul_nonneg (by norm_num [Lines.A]) (sub_nonneg.mpr h.reverseHalf)
variable {κ₀ t : ℕ}
def SleepFee72 (κ₀ t : ℕ) : Prop := κ₀ = 65865 ∧ t = 150000 ∨ κ₀ = 65000 ∧ t = 149729

def sleepFrac (κ₀ : ℕ) : ℚ := if κ₀ = 65000 then 650/651 else 20/21

def DormantBill72 (κ₀ : ℕ) (P : Phase) (z : Entry) : Prop :=
  ∃ M : ℚ, 0 ≤ M ∧ z.N*scale ≤ (p+1)*z.reverse72*z.G/c θ+M ∧
    M^4 * reciprocal (P.L₂*z.G)^3 ≤
      sleepFrac κ₀ * staticCoeff72 κ₀ * ((p+1)*z.G^2*z.reverse72/a θ)^3
variable {P : Phase} {z : Entry} {g h x y : ℚ}
theorem dormant_linear72 (hg : 0 ≤ g) (hh : 0 ≤ h) :
    (p+1)*(4*Lines.A*h)*g/c θ ≤ val 560653*g*h*scale := by
  have h₀ : (p+1)*(4*Lines.A)/c θ ≤ val 560653*scale := by
    norm_num [p,Lines.A,c,θ,val,unit,Certificate.rat,scale]
  simp only [div_eq_mul_inv] at h₀ ⊢
  linarith only [mul_le_mul_of_nonneg_right h₀ (mul_nonneg hg hh)]
theorem dormant_quartic72 (cost : SleepFee72 κ₀ t) (g : ℚ) (hh : 0 ≤ h) :
    sleepFrac κ₀ * staticCoeff72 κ₀ * ((p+1)*g^2*(4*Lines.A*h)/a θ)^3 ≤
      (val t*scale)^4 * (g^2*h)^3 := by
  have h₀ : sleepFrac κ₀ * staticCoeff72 κ₀ * ((p+1)*(4*Lines.A)/a θ)^3 ≤ (val t*scale)^4 := by
    rcases cost with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [sleepFrac,staticCoeff72,V,p,Lines.A,a,θ,val,unit,Certificate.rat,scale]
  simp only [div_eq_mul_inv] at h₀ ⊢
  linarith only [mul_le_mul_of_nonneg_right h₀ (pow_nonneg (mul_nonneg (sq_nonneg g) hh) 3)]
theorem DormantBill72.price {b : Tariff} (h : DormantBill72 κ₀ b.phase z)
    (hc : Loose72 z) (cost : SleepFee72 κ₀ b.tax.d₂) (he : b.tax.d₁ = 560653) :
    b.Sleeping z := by
  obtain ⟨M,hm,hN,hM⟩ := h
  intro x hx y hy hu v hv hv'
  rw [he]
  have h₀ := sub_nonneg.mpr hc.reverseHalf
  have hx' := hc.degree.trans hx
  have hy' := h₀.trans hy
  have h₁ := mul_le_mul hx hy h₀ hx'
  have h₂ := mul_le_mul (pow_le_pow_left₀ hc.degree hx 2) hy h₀ (sq_nonneg x)
  have h₃ := hM.trans (dormant_quartic72 cost z.G h₀)
  have h₄ := reciprocal_anti (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg b.tax.L₂))
  have h₅ := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le h₄ 3) (pow_nonneg hm 4)).trans h₃
  have h₆ := h₅.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) h₀) h₂ 3) (by positivity))
  rw [div_pow] at hv'
  have h₇ := (div_le_iff₀ (pow_pos hu 3)).mp hv'
  have hv₀ := val_nn b.tax.d₂
  have hs := scale_pos
  have h₈ : M ≤ val b.tax.d₂*v*scale := by
    by_contra! hlt
    have h₉ := pow_lt_pow_left₀ hlt (by positivity) (show 4 ≠ (0:ℕ) by decide)
    linarith only [h₆,mul_le_mul_of_nonneg_left h₇ (show 0 ≤ (val b.tax.d₂*scale)^4 by positivity),
      mul_lt_mul_of_pos_right h₉ (pow_pos hu 3)]
  apply le_of_mul_le_mul_right _ hs
  unfold Entry.reverse72 at hN
  linarith only [hN,dormant_linear72 hc.degree h₀,h₈,
    mul_le_mul_of_nonneg_left h₁ (mul_nonneg (val_nn 560653) hs.le)]
end Iris71.Dual
end
/- IrisEchoDues -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
open Module Submodule
variable {κ₀ : ℕ}
structure Dues (κ₀ : ℕ) (c : Phase) (z : Entry) (u v r : ℚ) : Prop where
  rate : r ≤ z.G
  static : 0 ≤ v
  order : 0 ≤ u
  product : z.reverse72 = u*v
  cubic : z.N*Census.scale ≤ Tuned.staticCoeff72 κ₀*v^3
  trimmed : v < 11 → z.N ≤ 16/10000*v^3
  incidence : reciprocal (c.L₂*z.G) *
    (z.N*Census.scale - (Census.p+1)*z.G*z.reverse72/Link.c θ) ≤ (Census.p+1)*z.G*r*u/Plane.a θ
theorem Dues.bill {r : ℚ} {c : Phase} {z : Entry} {u v : ℚ} (q : Dues κ₀ c z u v r)
    (hc : Loose72 z) (hG : z.G ≤ 668) (hG' : κ₀ = 65865 → z.G ≤ 100) (hL : c.L₂ ≤ 276686)
    (hk : κ₀ = 65865 ∨ κ₀ = 65000) : DormantBill72 κ₀ c z := by
  let L := (Census.p+1)*z.G*z.reverse72/Link.c θ
  let M := max 0 (z.N*Census.scale - L)
  have hm : 0 ≤ M := le_max_left _ _
  have hr := hc.R_nn
  have hg := hc.degree
  have hh := Census.p_pos
  have ha := Link.c_pos Dual.slope
  have h₀ : 0 ≤ L := by unfold L; positivity
  have hv := q.static
  have hu := q.order
  have hc' : 0 ≤ Tuned.staticCoeff72 κ₀ := by unfold Tuned.staticCoeff72 V; positivity
  have h₂ : M*reciprocal (c.L₂*z.G) ≤ (Census.p+1)*z.G^2*u/Plane.a θ := by
    have hp := Dual.slope.ap
    rw [mul_comm]
    rcases le_total (z.N*Census.scale-L) 0 with he|he
    · rw [show M = 0 from max_eq_left he,mul_zero]
      positivity
    rw [show M = _ from max_eq_right he]
    apply q.incidence.trans
    rw [sq,←mul_assoc (Census.p+1)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q.rate (by positivity)) hu) hp.le
  -- Keep the linear term when bounding the residual payment.
  have h₁ : M ≤ sleepFrac κ₀ * Tuned.staticCoeff72 κ₀*v^3 := by
    have hsf : 0 ≤ sleepFrac κ₀ := by unfold sleepFrac; split_ifs <;> norm_num
    apply max_le (by positivity)
    rcases lt_or_ge v 11 with hv'|hv'
    · have ht : 16/10000*Census.scale ≤ sleepFrac κ₀*Tuned.staticCoeff72 κ₀ := by
        rcases hk with rfl|rfl <;> norm_num [sleepFrac,Census.scale,Tuned.staticCoeff72,V]
      linarith only [mul_le_mul_of_nonneg_right (q.trimmed hv') Census.scale_pos.le,
        mul_le_mul_of_nonneg_right ht (pow_nonneg hv 3),h₀]
    rcases hk with rfl|rfl
    · have hG100 : z.G ≤ 100 := hG' rfl
      have hw : 1/10 ≤ reciprocal (c.L₂*z.G) := by
        have hl : (c.L₂:ℚ) ≤ 276686 := by exact_mod_cast hL
        exact le_trans (by norm_num [reciprocal])
          (reciprocal_anti (mul_le_mul hl hG100 hg (by norm_num)))
      have ht : 1/10 * (z.N*Census.scale-L) ≤ (Census.p+1)*z.G^2*u/Plane.a θ :=
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℚ) ≤ 1/10)).trans
          ((mul_le_mul_of_nonneg_right hw hm).trans (by rw [mul_comm]; exact h₂))
      have hx : 0 ≤ (Census.p+1)*z.G*u := by positivity
      have hy := mul_le_mul_of_nonneg_left hv' hx
      have hz := mul_le_mul_of_nonneg_left hG100 hx
      unfold L at ht ⊢
      rw [q.product] at ht ⊢
      norm_num [sleepFrac,Plane.a,Link.c,θ] at ht ⊢
      linarith only [ht,hx,hy,hz,q.cubic]
    · have hw : 1/50 ≤ reciprocal (c.L₂*z.G) := by
        have hl : (c.L₂:ℚ) ≤ 276686 := by exact_mod_cast hL
        exact le_trans (by norm_num [reciprocal])
          (reciprocal_anti (mul_le_mul hl hG hg (by norm_num)))
      have ht : 1/50 * (z.N*Census.scale-L) ≤ (Census.p+1)*z.G^2*u/Plane.a θ :=
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℚ) ≤ 1/50)).trans
          ((mul_le_mul_of_nonneg_right hw hm).trans (by rw [mul_comm]; exact h₂))
      have hx : 0 ≤ (Census.p+1)*z.G*u := by positivity
      have hy := mul_le_mul_of_nonneg_left hv' hx
      have hz := mul_le_mul_of_nonneg_left hG hx
      unfold L at ht ⊢
      rw [q.product] at ht ⊢
      norm_num [sleepFrac,Plane.a,Link.c,θ] at ht ⊢
      linarith only [ht,hx,hy,hz,q.cubic]
  refine ⟨M,hm,?_,?_⟩
  · rw [show (Census.p+1)*z.reverse72*z.G/Link.c θ = L from by unfold L;ring]
    exact (sub_le_iff_le_add'.mp (le_max_right _ _))
  have hsf₀ : 0 ≤ sleepFrac κ₀ := by unfold sleepFrac; split_ifs <;> norm_num
  have h₃ := mul_le_mul h₁
    (pow_le_pow_left₀ (mul_nonneg hm (reciprocal_nn _)) h₂ 3)
    (pow_nonneg (mul_nonneg hm (reciprocal_nn _)) 3) (mul_nonneg (mul_nonneg hsf₀ hc') (pow_nonneg hv 3))
  rw [q.product]
  convert h₃ using 1 <;> ring
end Iris71.Geo.Echo
end
end

/- IrisEchoPolynomial -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
def cap (t v : ℚ) := (65/10000)*t*v+(264/10000)*t
theorem cap_pos {t : ℚ} (ht : 0 < t) (v : ℚ) (hv : 0 ≤ v) : 0 < cap t v := by
  unfold cap
  positivity
theorem cap_mono {t t' v : ℚ} (hv : 0 ≤ v) (ht : 0 ≤ t) (h : t ≤ t') :
    cap t v ≤ cap t' v := by
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) hv)
    (mul_le_mul_of_nonneg_left h (by norm_num))
def Balance (l t : ℚ) := ∀ v : ℚ, 0 ≤ v →
  16/10000*v^3*(cap t v - 303/10000*v) ≤ 303/10000*l/2*cap t v
theorem balance_small : Balance (1) (5/2) := by
  intro v hv
  unfold cap
  apply sub_nonneg.mp
  rw [show 303/10000*(1:ℚ)/2*(65/10000*(5/2)*v+264/10000*(5/2)) -
      16/10000*v^3*(65/10000*(5/2)*v+264/10000*(5/2)-303/10000*v) =
      (v-327/100)^2*(281/12500000*v^2+25887/625000000*v+3813147/125000000000)+
      17499921/6250000000000*v+842139004437/1250000000000000 by ring]
  positivity
theorem balance_big : Balance (5/2) (3) := by
  intro v hv
  unfold cap
  apply sub_nonneg.mp
  rw [show 303/10000*(5/2:ℚ)/2*(65/10000*(3)*v+264/10000*(3)) -
      16/10000*v^3*(65/10000*(3)*v+264/10000*(3)-303/10000*v) =
      (v-509/100)^2*(27/1562500*v^2+3843/78125000*v+829161/15625000000)+
      27172953/6250000000000*v+253883263959/156250000000000 by ring]
  positivity
theorem Balance.tally {l t v N h G : ℚ} (b : Balance l t)
    (hl : 0 < l) (hl' : l ≤ G) (ht : G ≤ t)
    (hv : 0 ≤ v) (hn : 0 ≤ N) (hh : 0 ≤ h)
    (hc : N ≤ 16/10000*v^3) (hu : N*v ≤ cap G v*h) :
    N ≤ 303/10000 * (h+G/2) := by
  have h₁ := hu.trans (mul_le_mul_of_nonneg_right (cap_mono hv (hl.le.trans hl') ht) hh)
  have h₂ := cap_pos (hl.trans_le (hl'.trans ht)) v hv
  by_contra! h₃
  have h₄ : 303/10000*l/2*cap t v < N*(cap t v-303/10000*v) := by
    linarith only [h₁,mul_lt_mul_of_pos_right h₃ h₂,mul_le_mul_of_nonneg_right hl' h₂.le]
  have h₅ : 0 ≤ cap t v-303/10000*v := by
    by_contra! h₆
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hn h₆.le))
      ((show 0 < 303/10000*l/2*cap t v by positivity).trans h₄)
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hc h₅).trans (b v hv))) h₄
end Iris71.Geo.Echo
end
end

/- IrisEchoSmall -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {κ₀ : ℕ} {c : Phase} {z : Entry} {u v : ℚ}
variable {r : ℚ}
theorem Dues.compressed (b : Dues κ₀ c z u v r) (hc : Loose72 z) (hl : c.L₂ ≤ 276686)
    (hg : z.G ≤ 3) (hr : r ≤ 232/100) : z.N * v ≤ cap z.G v * (z.J-z.G/2) := by
  have h₁ : reciprocal (c.L₂*z.G) = 10/89 := by
    apply le_antisymm (min_le_left _ _)
    apply le_trans _ (reciprocal_anti (mul_le_mul
      (show (c.L₂:ℚ) ≤ 276686 by exact_mod_cast hl) hg hc.degree (by norm_num)))
    norm_num [reciprocal,min_def,max_def]
  have h₂ := mul_le_mul_of_nonneg_right b.incidence b.static
  rw [div_mul_eq_mul_div,mul_assoc _ u v,←b.product,h₁] at h₂
  let h := z.J-z.G/2
  have h₃ : 0 ≤ h := sub_nonneg.mpr hc.reverseHalf
  have h₄ : z.reverse72 = 4*Certificate.Corridor.Auction.Lines.A*h := rfl
  rw [h₄] at h₂
  change z.N*v ≤ cap z.G v*h
  norm_num [Census.scale,Census.p,Certificate.Corridor.Auction.Lines.A,θ,Link.c,Plane.a,cap] at h₂ ⊢
  linarith only [h₂,mul_nonneg hc.degree h₃,
    mul_le_mul_of_nonneg_right hr (mul_nonneg hc.degree h₃),
    mul_nonneg (mul_nonneg hc.degree b.static) h₃]
theorem Dues.low (b : Dues κ₀ c z u v r) (hc : Loose72 z) (hl : c.L₂ ≤ 276686)
    (h₁ : 1 ≤ z.G) (hg : z.G ≤ 3) (hr : r ≤ 232/100) : z.N ≤ val 3030000*z.J := by
  have hn := b.compressed hc hl hg hr
  have h₂ := sub_nonneg.mpr hc.reverseHalf
  by_cases hv : 11 ≤ v
  · have hcap : cap 3 v ≤ 303/10000*v := by
      unfold cap
      linarith only [hv]
    have ht := (cap_mono b.static hc.degree hg).trans hcap
    have hu := hn.trans (mul_le_mul_of_nonneg_right ht h₂)
    have hv' : 0 < v := by linarith only [hv]
    apply le_of_mul_le_mul_right _ hv'
    norm_num [val,unit,Certificate.rat]
    linarith only [hu,mul_nonneg hc.degree b.static]
  have h₃ := b.trimmed (lt_of_not_ge hv)
  rw [show val 3030000 = 303/10000 by norm_num [val,unit,Certificate.rat],
    show z.J = z.J-z.G/2+z.G/2 by ring]
  rcases le_total z.G (5/2) with h|h
  · exact balance_small.tally (by norm_num) h₁ h b.static hc.samples h₂ h₃ hn
  exact balance_big.tally (by norm_num) h hg b.static hc.samples h₂ h₃ hn
end Iris71.Geo.Echo
end
end

/- AtlasSlicesCut71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
open Iris71.Geo.Ruling
variable {f : MvPolynomial ι K} {x : ι → K}
variable {S : List (Ideal (MvPolynomial ι K))} {l₀ : List (MvPolynomial ι K)}
variable [Finite ι] [Infinite K]
theorem map_sum_bound {T : Type} {f g : T → ℚ} {t : List T}
    (h : ∀ i ∈ t, f i ≤ g i) : (t.map f).sum ≤ (t.map g).sum := by
  induction t with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact add_le_add (h a (.head _)) (ih fun i hi => h i (.tail _ hi))
theorem sliced (hp : P.IsPrime) (hd : dim P = n+l₀.length) : ∃ S, Sliced P n l₀ S := by
  induction l₀ generalizing n P with
  | nil =>
    refine ⟨[P],?_,?_,?_⟩
    · intro J h
      obtain rfl := List.mem_singleton.mp h
      exact ⟨hp,le_rfl,hd,by simp⟩
    · intro x hx _
      exact .inl ⟨P,.head _,hx⟩
    · intro r _ _
      simp
  | cons f l ih =>
    have he : dim P = n+l.length+1 := by simpa [Nat.add_assoc] using hd
    by_cases hh : f ∈ P
    · obtain ⟨C,hC⟩ := ih (n:=n+1) hp (by omega)
      refine ⟨[],by simp,?_,?_⟩
      · intro x hx hz
        right
        rcases hC.covers x hx (fun g hg => hz g (.tail _ hg)) with ⟨J,hj,hxj⟩|⟨J,hj,hl,hdj,hm,hxj⟩
        · obtain ⟨hj',hl,hdj,hm⟩ := hC.has J hj
          exact ⟨J,hj',hl,by omega,by simpa only [List.forall_mem_cons] using And.intro (hl hh) hm,hxj⟩
        · exact ⟨J,hj,hl,by omega,by simpa only [List.forall_mem_cons] using And.intro (hl hh) hm,hxj⟩
      · intro r hr h
        exact mixed_nonneg (proper_append (proper_varied _) hr) (by simp only [hd,List.length_append,List.length_map,h]; omega)
    obtain ⟨C,hC⟩ := proper_cut hp hh he
    have hex : ∀ J, ∃ S, J ∈ C → Sliced J n l S := by
      intro J
      by_cases hj : J ∈ C
      · obtain ⟨h0,_,_,h1⟩ := hC.has J hj
        obtain ⟨S,hS⟩ := ih h0 h1
        exact ⟨S,fun _ => hS⟩
      · exact ⟨[],fun h => (hj h).elim⟩
    choose F hF using hex
    refine ⟨C.flatMap F,?_,?_,?_⟩
    · intro J hJ
      obtain ⟨M,hm,h⟩ := List.mem_flatMap.mp hJ
      obtain ⟨_,hl,hf,_⟩ := hC.has M hm
      obtain ⟨hj,hl',hdj,hg⟩ := (hF M hm).has J h
      exact ⟨hj,hl.trans hl',hdj,by simpa only [List.forall_mem_cons] using And.intro (hl' hf) hg⟩
    · intro x hx hz
      obtain ⟨M,hm,hx'⟩ := through hp he hC hx (hz f (.head _))
      obtain ⟨_,hl,hf,_⟩ := hC.has M hm
      rcases (hF M hm).covers x hx' (fun g hg => hz g (.tail _ hg)) with ⟨J,hj,hxj⟩|⟨J,hj,hl',hdj,hg,hxj⟩
      · exact .inl ⟨J,List.mem_flatMap.mpr ⟨M,hm,hj⟩,hxj⟩
      · exact .inr ⟨J,hj,hl.trans hl',hdj,by
          simpa only [List.forall_mem_cons] using And.intro (hl' hf) hg,hxj⟩
    · intro r hr h
      rw [flat_sum]
      refine le_trans ?_ (hC.globals (l.map (varied K) ++ r) (varied K f)
        (proper_append (proper_varied _) hr) (by simp [h,Nat.add_comm]) (varied_good _)
          (Submodule.subset_span (by simp)))
      exact map_sum_bound fun J hj => (hF J hj).bound r hr h
end Atlas71.Multi.External
end
end

/- AtlasIdentify71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
open Iris71.Geo.Ruling
variable {f : MvPolynomial ι K} {x : ι → K}
variable {S : List (Ideal (MvPolynomial ι K))} {l₀ : List (MvPolynomial ι K)}
variable [Finite ι] [Infinite K]
local notation "Z₁" => MvPolynomial (ι ⊕ ι) K
variable {J : Ideal (MvPolynomial (ι ⊕ ι) K)} {Q₁ : Ideal (MvPolynomial ι K)}
variable {C : List (Ideal (MvPolynomial (ι ⊕ ι) K))}
variable {v : List ι} [IsAlgClosed K]
def eqn (K : Type) [Field K] (i : ι) : MvPolynomial (ι ⊕ ι) K :=
  lmap K ι ι («X» i) - rmap K ι ι («X» i)
def base (J : Ideal Z₁) := J.comap (lmap K ι ι)
def collapse (K ι : Type) [Field K] :
    MvPolynomial (ι ⊕ ι) K →ₐ[K] MvPolynomial ι K := rename (Sum.elim id id)
theorem values_eq (h : ∀ i, eqn K i ∈ J) (y : pts J) :
    y.val = Sum.elim (y.val ∘ Sum.inl) (y.val ∘ Sum.inl) := by
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    have e := y.property _ (h i)
    simpa [eqn,lmap,rmap,sub_eq_zero] using (sub_eq_zero.mp
      (show y.val (Sum.inl i) - y.val (Sum.inr i) = 0 by simpa [eqn,lmap,rmap] using e)).symm
theorem base_dim (hj : J.IsPrime) (h : ∀ i, eqn K i ∈ J) : dim (base J) = dim J := by
  have he : (base J).comap (collapse K ι) = J := by
    ext f
    change lmap K ι ι (collapse K ι f) ∈ J ↔ f ∈ J
    rw [← vanish hj,← vanish hj]
    apply forall_congr'
    intro y
    rw [lmap,collapse,aeval_rename,aeval_rename]
    have hh : y.val ∘ Sum.inl ∘ (Sum.elim id id : ι ⊕ ι → ι) = y.val := by
      conv => rhs;rw [values_eq h y]
      ext i
      cases i <;> rfl
    rw [Function.comp_assoc,hh]
  exact le_antisymm (dim_pullback _ hj) (by
    conv => lhs;rw [←he]
    exact dim_pullback _ (hj.comap _))
theorem base_contains (hj : J.IsPrime) (hl : outer P Q₁ ≤ J) (h : ∀ i, eqn K i ∈ J) :
    P ≤ base J ∧ Q₁ ≤ base J := by
  constructor
  · intro f hf
    apply hl
    exact outer_mem.mpr fun x y => by rw [lmap,aeval_rename];exact x.property f hf
  intro f hf
  have hr : rmap K ι ι f ∈ J := hl (outer_mem.mpr fun x y => by
    rw [rmap,aeval_rename];exact y.property f hf)
  apply (vanish hj).mp
  intro y
  have he := y.property _ hr
  rw [lmap,aeval_rename]
  rw [values_eq h y,rmap,aeval_rename] at he
  exact he
theorem base_point (hx : Sum.elim x x ∈ zeroLocus K J) : x ∈ zeroLocus K (base J) := by
  intro f hf
  have he := hx (lmap K ι ι f) hf
  rw [lmap,aeval_rename] at he
  exact he
end Atlas71.Multi.External
end
end

/- AtlasShared71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
open Iris71.Geo.Ruling
variable {f : MvPolynomial ι K} {x : ι → K}
variable {S : List (Ideal (MvPolynomial ι K))} {l₀ : List (MvPolynomial ι K)}
variable [Finite ι] [Infinite K]
local notation "Z₁" => MvPolynomial (ι ⊕ ι) K
variable {J : Ideal (MvPolynomial (ι ⊕ ι) K)} {Q₁ : Ideal (MvPolynomial ι K)}
variable {C : List (Ideal (MvPolynomial (ι ⊕ ι) K))}
variable {v : List ι} [IsAlgClosed K]
theorem base_price (hj : J.IsPrime) (h : ∀ i, eqn K i ∈ J)
    (ha : Good A) (hd : dim J = 1) :
    mixed (base J) [A] ≤ mixed J [west ι A] := by
  letI := Fintype.ofFinite ι
  have he := base_dim hj h
  obtain ⟨d,hd',hm⟩ := projection_degree hj (lmap K ι ι) he.symm
  have hn : ProperList [A] := by simpa [ProperList] using ha
  have hle : dim (base J) ≤ [A].length := by rw [he,hd]; exact le_rfl
  refine le_trans ?_ (hm [A] hn hle).ge
  exact le_mul_of_one_le_left (mixed_nonneg hn hle) (by exact_mod_cast hd')
theorem eliminate_dup {I : Type} {a : List I} {b : I → ℚ}
    (h : ∀ i ∈ a, 0 ≤ b i) : ∑ i ∈ a.toFinset, b i ≤ (a.map b).sum := by
  induction a with
  | nil => simp
  | cons i t ih =>
    rw [List.toFinset_cons,List.map_cons,List.sum_cons]
    have ht := ih fun j hj => h j (.tail _ hj)
    by_cases e : i ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem e]
      exact ht.trans (le_add_of_nonneg_left (h i (.head _)))
    rw [Finset.sum_insert e]
    exact add_le_add le_rfl ht
structure Shared (P Q : Ideal L) (v : List ι) (S : Finset (Ideal L)) : Prop where
  has : ∀ J ∈ S, J.IsPrime ∧ P ≤ J ∧ Q ≤ J ∧ dim J = 1
  covers : ∀ x ∈ zeroLocus K P, x ∈ zeroLocus K Q →
    (∃ J ∈ S, x ∈ zeroLocus K J) ∨
    ∃ J : Ideal L, J.IsPrime ∧ P ≤ J ∧ Q ≤ J ∧ 2 ≤ dim J ∧ x ∈ zeroLocus K J
  bound : ∀ A, Good A → ∑ J ∈ S, mixed J [A] ≤
    mixed (outer P Q) (((v.map (eqn K)).map (varied K)) ++ [west ι A])
theorem shared (hp : P.IsPrime) (hq : Q₁.IsPrime)
    (hv : ∀ i, i ∈ v) (hd : dim P + dim Q₁ = 1+v.length) : ∃ S, Shared P Q₁ v S := by
  obtain ⟨C,hC⟩ := sliced (n:=1) (l₀:=v.map (eqn K)) (outer_prime hp hq)
    (by rw [outer_dim hp hq,List.length_map,hd])
  have he : ∀ J ∈ C, ∀ i, eqn K i ∈ J := fun J hJ i =>
    (hC.has J hJ).2.2.2 _ (List.mem_map.mpr ⟨i,hv i,rfl⟩)
  have hs : ∀ J ∈ C.map base, J.IsPrime ∧ P ≤ J ∧ Q₁ ≤ J ∧ dim J = 1 := by
    intro J hj
    obtain ⟨M,hm,rfl⟩ := List.mem_map.mp hj
    obtain ⟨hm',hl,h1,_⟩ := hC.has M hm
    obtain ⟨h₂,h₃⟩ := base_contains hm' hl (he M hm)
    exact ⟨hm'.comap _,h₂,h₃,(base_dim hm' (he M hm)).trans h1⟩
  refine ⟨(C.map base).toFinset,fun J hj => hs J (List.mem_toFinset.mp hj),?_,?_⟩
  · intro x hx hy
    have hx' : Sum.elim x x ∈ zeroLocus K (outer P Q₁) :=
      fun f hf => outer_mem.mp hf ⟨x,hx⟩ ⟨x,hy⟩
    have hz : ∀ f ∈ v.map (eqn K), aeval (Sum.elim x x) f = 0 := by
      intro f hf
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
      simp [eqn,lmap,rmap]
    rcases hC.covers _ hx' hz with ⟨J,hj,hj'⟩|⟨J,hj,hl,hdj,hg,hxj⟩
    · exact .inl ⟨base J,List.mem_toFinset.mpr (List.mem_map.mpr ⟨J,hj,rfl⟩),base_point hj'⟩
    have he' : ∀ i, eqn K i ∈ J := fun i => hg _ (List.mem_map.mpr ⟨i,hv i,rfl⟩)
    obtain ⟨h₁,h₂⟩ := base_contains hj hl he'
    exact .inr ⟨base J,hj.comap _,h₁,h₂,(base_dim hj he').symm ▸ hdj,base_point hxj⟩
  · intro A ha
    have hn : ProperList [A] := by simpa [ProperList] using ha
    refine (eliminate_dup (fun J hj => mixed_nonneg hn (I:=J) (by
      rw [(hs _ hj).2.2.2];exact le_rfl))).trans ?_
    rw [List.map_map]
    refine le_trans (map_sum_bound (g:=fun J => mixed J [west ι A]) fun J hj =>
      base_price (hC.has J hj).1 (he J hj) ha (hC.has J hj).2.2.1) ?_
    exact hC.bound _ (by simpa [ProperList] using west_good (τ:=ι) ha) rfl
end Atlas71.Multi.External
end
end

/- AtlasStepCost71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
open Iris71.Geo.Ruling
variable {f : MvPolynomial ι K} {x : ι → K}
variable {S : List (Ideal (MvPolynomial ι K))} {l₀ : List (MvPolynomial ι K)}
variable [Finite ι] [Infinite K]
local notation "Z₁" => MvPolynomial (ι ⊕ ι) K
variable {J : Ideal (MvPolynomial (ι ⊕ ι) K)} {Q₁ : Ideal (MvPolynomial ι K)}
variable {C : List (Ideal (MvPolynomial (ι ⊕ ι) K))}
variable {v : List ι} [IsAlgClosed K]
structure Price (J : Ideal L) («X» «Y» : Submodule K L) (n : ℕ) : Prop where
  first : Good «X»
  last : Good «Y»
  valid : ∀ l, ProperList l → dim J ≤ l.length+1 → n*mixed J («X»::l) ≤ mixed J («Y»::l)
theorem Price.next (h : Price P A D n) (hl : ProperList l) (hd : dim P ≤ l.length+1) :
    n*mixed P (A::l) ≤ mixed P (l ++ [D]) := by
  refine (h.valid l hl hd).trans_eq (mixed_perm (hl.cons h.last) hd ?_)
  simpa using (show (D::(l++[])).Perm (l++[D]) from List.perm_middle.symm)
theorem xprice (J : Ideal Z₁) (i : ι) (hA : Good A) (hx : «X» i ∈ A) (hD : Good D)
    (hle : A^n ≤ D) : Price J (varied K (eqn K i)) (both D D) n := by
  refine ⟨varied_good _,both_good hD hD,?_⟩
  intro l hl hd
  have h₁ : (west ι A)^n ≤ west ι D := by
    rw [west,west,carry,carry,←Submodule.map_pow]
    exact Submodule.map_mono hle
  have h₂ : (east ι A)^n ≤ east ι D := by
    rw [east,east,carry,carry,←Submodule.map_pow]
    exact Submodule.map_mono hle
  exact diff_price hl hd (west_good ι hA) (east_good ι hA) (both_good hD hD)
    ⟨_,hx,rfl⟩ ⟨_,hx,rfl⟩ (h₁.trans le_sup_left) (h₂.trans le_sup_right)
theorem seed_price (J : Ideal Z₁) (i : ι) (hA : Good A) (hx : «X» i ∈ A) :
    Price J (varied K (eqn K i)) (dual A A) 1 := by
  refine ⟨varied_good _,dual_good hA hA,?_⟩
  intro l hl hd
  rw [Nat.cast_one,one_mul]
  apply mixed_mono hl hd (varied_good _) (dual_good hA hA)
  apply Submodule.span_le.mpr
  rintro _ (rfl|hr)
  · exact (dual_good hA hA).1
  rw [Set.mem_singleton_iff] at hr
  rw [hr,eqn]
  have hl : lmap K ι ι («X» i) ∈ west ι A := ⟨_,hx,rfl⟩
  have hr : rmap K ι ι («X» i) ∈ east ι A := ⟨_,hx,rfl⟩
  exact Submodule.sub_mem _
    (by simpa only [dual,mul_one] using Submodule.mul_mem_mul hl (east_good ι hA).1)
    (by simpa only [dual,one_mul] using Submodule.mul_mem_mul (west_good ι hA).1 hr)
end Atlas71.Multi.External
end
end

/- AtlasStepFees71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Multi.External
open Finset Module Koala73.Geometry
open scoped Classical Pointwise
open MvPolynomial
variable {K ι τ σ κ : Type} [Field K]
local notation "L" => MvPolynomial ι K
local notation "R" => MvPolynomial τ K
local notation "Z" => MvPolynomial (ι ⊕ τ) K
variable {A D : Submodule K (MvPolynomial ι K)} {B E : Submodule K (MvPolynomial τ K)}
variable {P : Ideal (MvPolynomial ι K)} {Q : Ideal (MvPolynomial τ K)}
variable {l : List (Submodule K (MvPolynomial ι K))} {r : List (Submodule K (MvPolynomial τ K))}
variable {n m k j : ℕ}
open Iris71.Geo.Ruling
variable {f : MvPolynomial ι K} {x : ι → K}
variable {S : List (Ideal (MvPolynomial ι K))} {l₀ : List (MvPolynomial ι K)}
variable [Finite ι] [Infinite K]
local notation "Z₁" => MvPolynomial (ι ⊕ ι) K
variable {J : Ideal (MvPolynomial (ι ⊕ ι) K)} {Q₁ : Ideal (MvPolynomial ι K)}
variable {C : List (Ideal (MvPolynomial (ι ⊕ ι) K))}
variable {v : List ι} [IsAlgClosed K]
variable {U V W H G F : Submodule K (MvPolynomial ι K)}
theorem ok3 (ha : Good A) (hD : Good D) (hu : Good U) : ProperList [A,D,U] :=
  (((show ProperList [] by simp [ProperList]).cons hu).cons hD).cons ha
theorem three_price (h₁ : Price P U D n) (h₂ : Price P V D m) (h₃ : Price P W D k)
    (hh : Good H) (hg : Good G) (ha : Good A) (hd : dim P ≤ 6) :
    (k:ℚ)*m*n*mixed P [U,V,W,H,G,A] ≤ mixed P [H,G,A,D,D,D] := by
  have he := h₁.last
  have h₄ := h₁.next (((ok3 hh hg ha).cons h₃.first).cons h₂.first) hd
  have h₅ := h₂.next (((ok3 hg ha he).cons hh).cons h₃.first) hd
  have h₆ := h₃.next (((ok3 ha he he).cons hg).cons hh) hd
  rw [mul_assoc,mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left h₄ (Nat.cast_nonneg m)).trans h₅)
    (Nat.cast_nonneg k)).trans h₆
theorem pair_price (h₁ : Price P U A 1) (h₂ : Price P V D 1)
    (hl : ProperList l) (hd : dim P ≤ l.length+2) :
    mixed P (U::V::l) ≤ mixed P (A::D::l) := by
  have h₃ := h₁.valid _ (hl.cons h₂.first) hd
  have h₄ := h₂.valid _ (hl.cons h₁.last) hd
  rw [Nat.cast_one,one_mul,mixed_perm (I:=P) ((hl.cons h₂.first).cons h₁.last)
    hd (List.Perm.swap V A l)] at h₃
  rw [Nat.cast_one,one_mul,mixed_perm (I:=P) ((hl.cons h₁.last).cons h₂.last)
    hd (List.Perm.swap A D l)] at h₄
  exact h₃.trans h₄
theorem second_mul (hu : Good U) (ha : Good A) (hd' : Good D)
    (hl : ProperList l) (hd : dim P ≤ l.length+2) :
    mixed P (U::A*D::l) = mixed P (U::A::l) + mixed P (U::D::l) := by
  rw [mixed_perm ((hl.cons (ha.mul hd')).cons hu) hd (List.Perm.swap (A*D) U l),
    mixed_mul (hl.cons hu) hd ha hd',
    mixed_perm ((hl.cons hu).cons ha) hd (List.Perm.swap U A l),
    mixed_perm ((hl.cons hu).cons hd') hd (List.Perm.swap U D l)]
theorem split_both (hu : Good U) (hv : Good V) (ha : Good A) (hd' : Good D)
    (hl : ProperList l) (hd : dim P ≤ l.length+2) :
    mixed P (U*V::A*D::l) = (mixed P (U::A::l) + mixed P (U::D::l)) +
      (mixed P (V::A::l) + mixed P (V::D::l)) := by
  rw [mixed_mul (hl.cons (ha.mul hd')) hd hu hv, second_mul hu ha hd' hl hd,second_mul hv ha hd' hl hd]
end Atlas71.Multi.External
end
end

/- AtlasPairSlot71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pairing
open Atlas71 Atlas71.Multi Atlas71.Multi.External Koala73.Geometry Finset
open scoped Classical Pointwise
open MvPolynomial (zeroLocus)
open Iris71.Dual (θ)
local notation "ι" => Fin 5
local notation "B₀" => MvPolynomial (Fin 5 ⊕ Fin 5) Ω
variable {P Q : Ideal R} {A H : System} {U V : Submodule Ω (MvPolynomial (Fin 5 ⊕ Fin 5) Ω)}
variable {d n : ℕ} {i : Fin 5} {C : Finset (Ideal R)}
abbrev jetBoth := both «Y» «Y»
abbrev facet (i : ι) := varied Ω (eqn Ω i)
abbrev row : List ι := [0,1,2,3,4]
theorem proper_jet : Good jetBoth := both_good jet_good jet_good
theorem dims (hp : Parent P false) (hq : Parent Q false) : dim (outer P Q) = 6 := by
  rw [outer_dim hp.prime hq.prime,hp.size,hq.size]
theorem atom (J : Ideal B₀) (i : Fin 3)
    (hn : n ≤ 88024) (hd : n*i.val ≤ 28896) :
    Price J (facet (xSlot slots i)) jetBoth n := by
  let A := boxSpace slots Ω 1 i.val ![0,0]
  have ha : Good A := box_good ..
  have hx : (MvPolynomial.X (xSlot slots i) : R) ∈ A := by
    apply (MvPolynomial.monomial_mem_restrictSupport Ω).mpr
    left
    fin_cases i <;> simp [box,xSlot,seedSlot]
  apply xprice _ _ ha hx jet_good
  intro f hf
  exact box_incl slots (show n*1 ≤ 88024 by omega) hd
    (show ∀ k, n*(![0,0] : Fin 2 → ℕ) k ≤ (![0,0] : Fin 2 → ℕ) k by
      intro k;fin_cases k <;> simp) (box_pow slots hf)
theorem price0' (J : Ideal B₀) : Price J (facet 0) jetBoth 88024 :=
  atom J 0 le_rfl (by decide)
theorem price1' (J : Ideal B₀) : Price J (facet 1) jetBoth 28896 :=
  atom J 1 (by decide) (by decide)
theorem price2' (J : Ideal B₀) : Price J (facet 2) jetBoth 14448 :=
  atom J 2 (by decide) (by decide)
theorem price3' (J : Ideal B₀) : Price J (facet 3) (dual S S) 1 :=
  Atlas71.Multi.External.seed_price J 3 S_good (by rw [S_varied];exact Submodule.subset_span (by simp))
theorem price4' (J : Ideal B₀) : Price J (facet 4) (dual T T) 1 :=
  Atlas71.Multi.External.seed_price J 4 T_good (by rw [T_varied];exact Submodule.subset_span (by simp))
theorem jet_null (hp : Parent P false) : mixed P [«Y»,«Y»,«Y»] = 0 := by
  have hm := Flow.projection_drop hp.prime fromJet _
    (ok3 jet_box_good jet_box_good jet_box_good) hp.size.le
    (show dim (jetIdeal P) < 3 from Nat.lt_succ_of_le (show dim (jetIdeal P) = 2 from hp.jets).le)
  change mixed P [jetCarry jetBox,jetCarry jetBox,jetCarry jetBox] = 0 at hm
  rwa [jet_box_eq] at hm
end Iris71.Geo.Pairing
end
end

/- AtlasPairPrice71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pairing
open Atlas71 Atlas71.Multi Atlas71.Multi.External Koala73.Geometry Finset
open scoped Classical Pointwise
open MvPolynomial (zeroLocus)
open Iris71.Dual (θ)
local notation "ι" => Fin 5
local notation "B₀" => MvPolynomial (Fin 5 ⊕ Fin 5) Ω
variable {P Q : Ideal R} {A H : System} {U V : Submodule Ω (MvPolynomial (Fin 5 ⊕ Fin 5) Ω)}
variable {d n : ℕ} {i : Fin 5} {C : Finset (Ideal R)}
def scale : ℚ := 14448*28896*88024
def bill (P Q : Ideal R) (U : Submodule Ω B₀) :=
  mixed (outer P Q) [dual S S,dual T T,U,jetBoth,jetBoth,jetBoth]
theorem shared_bound (hp : Parent P false) (hq : Parent Q false)
    (hc : Shared P Q row C) (ha : Good A) :
    scale * ∑ J ∈ C, mixed J [A] ≤ bill P Q (west ι A) := by
  have hd := (dims hp hq).le
  let M := outer P Q
  have h₁ := price3' M
  have h₂ := price4' M
  have hw := west_good ι ha
  have hh := three_price (price0' M) (price1' M) (price2' M) h₁.first h₂.first hw hd
  push_cast at hh
  have hg := proper_jet
  refine (mul_le_mul_of_nonneg_left (hc.bound A ha) (show (0:ℚ) ≤ scale by
    unfold scale;norm_num)).trans (hh.trans ?_)
  exact pair_price h₁ h₂ ((ok3 hg hg hg).cons hw) hd
theorem swap_bill (hp : Parent P false) (hq : Parent Q false) (hu : Good U) :
    bill P Q U =
    mixed (outer P Q) [U,dual S S,dual T T,jetBoth,jetBoth,jetBoth] := by
  have hg := proper_jet
  exact mixed_perm ((((ok3 hg hg hg).cons hu).cons (dual_good T_good T_good)).cons
    (dual_good S_good S_good)) (dims hp hq).le
      (List.perm_middle (l₁:=[dual S S,dual T T]) (l₂:=[jetBoth,jetBoth,jetBoth]))
theorem jet_bound (hp : Parent P false) (hq : Parent Q false)
    (hc : Shared P Q row C) :
    scale * ∑ J ∈ C, mixed J [«Y»] ≤ bill P Q jetBoth := by
  have hg := proper_jet
  refine (shared_bound hp hq hc jet_good).trans ?_
  rw [swap_bill hp hq (west_good ι jet_good),swap_bill hp hq hg]
  exact mixed_mono (((ok3 hg hg hg).cons (dual_good T_good T_good)).cons
    (dual_good S_good S_good)) (dims hp hq).le (west_good ι jet_good) hg le_sup_left
def part (P Q : Ideal R) (U V W : Submodule Ω B₀) :=
  mixed (outer P Q) [U,V,W,jetBoth,jetBoth,jetBoth]
theorem spread_bill (hp : Parent P false) (hq : Parent Q false) (hu : Good U) :
    bill P Q U =
      (part P Q (west ι S) (west ι T) U + part P Q (west ι S) (east ι T) U) +
      (part P Q (east ι S) (west ι T) U + part P Q (east ι S) (east ι T) U) := by
  have hg := proper_jet
  exact split_both (west_good ι S_good) (east_good ι S_good)
    (west_good ι T_good) (east_good ι T_good) ((ok3 hg hg hg).cons hu) (dims hp hq).le
end Iris71.Geo.Pairing
end
end

/- AtlasPairCollect71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pairing
open Atlas71 Atlas71.Multi Atlas71.Multi.External Koala73.Geometry Finset
open scoped Classical Pointwise
open MvPolynomial (zeroLocus)
open Iris71.Dual (θ)
local notation "ι" => Fin 5
local notation "B₀" => MvPolynomial (Fin 5 ⊕ Fin 5) Ω
variable {P Q : Ideal R} {A H : System} {U V : Submodule Ω (MvPolynomial (Fin 5 ⊕ Fin 5) Ω)}
variable {d n : ℕ} {i : Fin 5} {C : Finset (Ideal R)}
variable {W : Submodule Ω (MvPolynomial (Fin 5 ⊕ Fin 5) Ω)} {l r : List System} {m : ℕ}
theorem collect (hp : Parent P false) (hq : Parent Q false)
    (hu : Good U) (hv : Good V) (hw : Good W)
    (n m : ℕ) (hl : ProperList l) (hr : ProperList r)
    (hn : 3 = n+l.length) (hm : 3 = m+r.length)
    (h : [jetBoth,jetBoth,jetBoth,U,V,W].Perm
       (List.replicate (n+m) jetBoth ++ separate l r)) :
    part P Q U V W = mixed P (List.replicate n «Y» ++ l) *
      mixed Q (List.replicate m «Y» ++ r) := by
  have hg := proper_jet
  have h₀ := (List.perm_append_comm (l₁:=[U,V,W]) (l₂:=[jetBoth,jetBoth,jetBoth])).trans h
  exact (mixed_perm ((((ok3 hg hg hg).cons hw).cons hv).cons hu)
    (dims hp hq).le h₀).trans (outer_price hp.prime hq.prime jet_good jet_good hl hr
      (hp.size.trans hn).le (hq.size.trans hm).le (by rw [dims hp hq];omega))
theorem roll3 (U V W : Submodule Ω B₀) :
    [jetBoth,jetBoth,jetBoth,U,V,W].Perm [jetBoth,jetBoth,jetBoth,W,U,V] :=
  List.Perm.append_left [jetBoth,jetBoth,jetBoth] (List.perm_middle (l₁:=[U,V]) (l₂:=[]))
theorem flip3 (U V W : Submodule Ω B₀) :
    [jetBoth,jetBoth,jetBoth,U,V,W].Perm [jetBoth,jetBoth,jetBoth,W,V,U] :=
  (List.Perm.append_left [jetBoth,jetBoth,jetBoth] (List.Perm.swap V U [W])).trans
    (roll3 V U W)
theorem ok1 (ha : Good A) : ProperList [A] :=
  (show ProperList [] by simp [ProperList]).cons ha
theorem nilok : ProperList ([] : List System) := by simp [ProperList]
theorem cost_seed (hp : Parent P false) (hq : Parent Q false) (ha : Good A)
    (hj : degreeJ Q = 0) :
    bill P Q (west ι A) = mixed P [«Y»,A,T]*mixed Q [«Y»,«Y»,S] +
      mixed P [«Y»,«Y»,A]*mixed Q [«Y»,S,T] := by
  have hs := west_good ι S_good
  have ht := west_good ι T_good
  have hs' := east_good ι S_good
  have ht' := east_good ι T_good
  have hw := west_good ι ha
  have h₀ : part P Q (west ι S) (west ι T) (west ι A) =
      mixed P [A,S,T] * mixed Q [«Y»,«Y»,«Y»] :=
    collect hp hq hs ht hw 0 3 (ok3 ha S_good T_good) nilok rfl rfl (roll3 _ _ _)
  have h₁ : part P Q (west ι S) (east ι T) (west ι A) =
      mixed P [«Y»,A,S] * mixed Q [«Y»,«Y»,T] :=
    collect hp hq hs ht' hw 1 2 ((ok1 S_good).cons ha) (ok1 T_good) rfl rfl (roll3 _ _ _)
  have h₂ : part P Q (east ι S) (west ι T) (west ι A) =
      mixed P [«Y»,A,T] * mixed Q [«Y»,«Y»,S] :=
    collect hp hq hs' ht hw 1 2 ((ok1 T_good).cons ha) (ok1 S_good) rfl rfl (flip3 _ _ _)
  have h₃ : part P Q (east ι S) (east ι T) (west ι A) =
      mixed P [«Y»,«Y»,A] * mixed Q [«Y»,S,T] :=
    collect hp hq hs' ht' hw 2 1 (ok1 ha) seeds_proper rfl rfl (roll3 _ _ _)
  have h₄ : mixed Q [«Y»,«Y»,T] = 0 := by unfold degreeJ at hj;linarith only [hj]
  rw [spread_bill hp hq hw,h₀,h₁,h₂,h₃,jet_null hq,h₄,mul_zero,mul_zero,zero_add,zero_add]
end Iris71.Geo.Pairing
end
end

/- AtlasPairRates71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pairing
open Atlas71 Atlas71.Multi Atlas71.Multi.External Koala73.Geometry Finset
open scoped Classical Pointwise
open MvPolynomial (zeroLocus)
open Iris71.Dual (θ)
local notation "ι" => Fin 5
local notation "B₀" => MvPolynomial (Fin 5 ⊕ Fin 5) Ω
variable {P Q : Ideal R} {A H : System} {U V : Submodule Ω (MvPolynomial (Fin 5 ⊕ Fin 5) Ω)}
variable {d n : ℕ} {i : Fin 5} {C : Finset (Ideal R)}
theorem cost_jet (hp : Parent P false) (hq : Parent Q false) (hj : degreeJ Q = 0) :
    bill P Q jetBoth = mixed P [«Y»,«Y»,T]*mixed Q [«Y»,«Y»,S] := by
  have hs := west_good ι S_good
  have ht := west_good ι T_good
  have hs' := east_good ι S_good
  have ht' := east_good ι T_good
  have hw := proper_jet
  have h₀ : part P Q (west ι S) (west ι T) jetBoth =
      mixed P [«Y»,S,T] * mixed Q [«Y»,«Y»,«Y»] :=
    collect hp hq hs ht hw 1 3 seeds_proper nilok rfl rfl (roll3 _ _ _)
  have h₁ : part P Q (west ι S) (east ι T) jetBoth =
      mixed P [«Y»,«Y»,S] * mixed Q [«Y»,«Y»,T] :=
    collect hp hq hs ht' hw 2 2 (ok1 S_good) (ok1 T_good) rfl rfl (roll3 _ _ _)
  have h₂ : part P Q (east ι S) (west ι T) jetBoth =
      mixed P [«Y»,«Y»,T] * mixed Q [«Y»,«Y»,S] :=
    collect hp hq hs' ht hw 2 2 (ok1 T_good) (ok1 S_good) rfl rfl (flip3 _ _ _)
  have h₃ : part P Q (east ι S) (east ι T) jetBoth =
      mixed P [«Y»,«Y»,«Y»] * mixed Q [«Y»,S,T] :=
    collect hp hq hs' ht' hw 3 1 nilok seeds_proper rfl rfl (roll3 _ _ _)
  have h₄ : mixed Q [«Y»,«Y»,T] = 0 := by unfold degreeJ at hj;linarith only [hj]
  rw [spread_bill hp hq hw,h₀,h₁,h₂,h₃,jet_null hq,jet_null hp,h₄,
    mul_zero,mul_zero,zero_mul,zero_add,zero_add,add_zero]
theorem first_bound (hp : Parent P false) (hq : Parent Q false) (hi : degreeI P = 0)
    (hj : degreeJ Q = 0) (hc : Shared P Q row C) :
    ∑ J ∈ C, lineN J ≤ degreeG P * degreeI Q / Link.c θ := by
  have hm := shared_bound hp hq hc S_good
  have h₄ : mixed P [«Y»,«Y»,S] = 0 := by unfold degreeI at hi;linarith only [hi]
  rw [cost_seed hp hq S_good hj,h₄,zero_mul,add_zero] at hm
  unfold scale at hm
  unfold lineN degreeG degreeI Link.c θ
  refine ((le_div_iff₀' (show (0:ℚ) < 14448*28896*88024 by norm_num)).mpr hm).trans_eq ?_
  ring
theorem second_bound (hp : Parent P false) (hq : Parent Q false)
    (hj : degreeJ Q = 0) (hc : Shared P Q row C) :
    ∑ J ∈ C, lineR J ≤ degreeG Q * degreeJ P / Link.c θ := by
  have hm := shared_bound hp hq hc T_good
  have h₄ : mixed P [«Y»,T,T] = 0 := (mixed_perm (ok3 jet_good T_good T_good)
    hp.size.le (List.Perm.swap T «Y» [T])).trans (Flow.reverse_zero hp jet_good)
  rw [cost_seed hp hq T_good hj,h₄,zero_mul,zero_add] at hm
  unfold scale at hm
  unfold lineR degreeG degreeJ Link.c θ
  refine ((le_div_iff₀' (show (0:ℚ) < 14448*28896*88024 by norm_num)).mpr hm).trans_eq ?_
  ring
theorem third_bound (hp : Parent P false) (hq : Parent Q false)
    (hj : degreeJ Q = 0) (hc : Shared P Q row C) :
    ∑ J ∈ C, mixed J [«Y»] ≤ 88024*degreeJ P*degreeI Q / Link.c θ := by
  have hm := jet_bound hp hq hc
  rw [cost_jet hp hq hj] at hm
  unfold scale at hm
  unfold degreeJ degreeI Link.c θ
  refine ((le_div_iff₀' (show (0:ℚ) < 14448*28896*88024 by norm_num)).mpr hm).trans_eq ?_
  ring
end Iris71.Geo.Pairing
end
end

/- AtlasDormant71 -/
section
set_option maxHeartbeats 1320000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Pairing
open Atlas71 Atlas71.Multi Atlas71.Multi.External Koala73.Geometry Finset
open scoped Classical Pointwise
open MvPolynomial (zeroLocus)
open Iris71.Dual (θ)
local notation "ι" => Fin 5
local notation "B₀" => MvPolynomial (Fin 5 ⊕ Fin 5) Ω
variable {P Q : Ideal R} {A H : System} {U V : Submodule Ω (MvPolynomial (Fin 5 ⊕ Fin 5) Ω)}
variable {d n : ℕ} {i : Fin 5} {C : Finset (Ideal R)}
theorem incidence (hp : Parent P false) (hq : Parent Q false)
    (hi : degreeI P = 0) (hj : degreeJ Q = 0) :
    ∃ C : Finset (Ideal R),
      (∀ J ∈ C, J.IsPrime ∧ P ≤ J ∧ Q ≤ J ∧ dim J = 1) ∧
      (∀ x ∈ zeroLocus Ω P, x ∈ zeroLocus Ω Q →
        (∃ J ∈ C, x ∈ zeroLocus Ω J) ∨
        ∃ J : Ideal R, J.IsPrime ∧ P ≤ J ∧ Q ≤ J ∧ 2 ≤ dim J ∧ x ∈ zeroLocus Ω J) ∧
      (∑ J ∈ C, lineN J) ≤ degreeG P * degreeI Q / Link.c θ ∧
      (∑ J ∈ C, lineR J) ≤ degreeG Q * degreeJ P / Link.c θ ∧
      (∑ J ∈ C, mixed J [«Y»]) ≤ 88024*degreeJ P*degreeI Q / Link.c θ := by
  obtain ⟨C,hc⟩ := shared (v:=row) hp.prime hq.prime
    (by intro i;fin_cases i <;> simp [row]) (by rw [hp.size,hq.size];rfl)
  exact ⟨C,hc.has,hc.covers,first_bound hp hq hi hj hc,second_bound hp hq hj hc,
    third_bound hp hq hj hc⟩
end Iris71.Geo.Pairing
end
end
/- IrisEchoRank -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {A B : Type} [CommRing A] [CommRing B] [Algebra Ω A] [Algebra Ω B]
variable {e : A ≃+* B} {D : Submodule Ω A} {E : Submodule Ω B}
def Linear (e : A ≃+* B) : Prop :=
  ∀ a : Ω, e (algebraMap Ω A a) = algebraMap Ω B (rotate a)
def Carries (e : A ≃+* B) (D : Submodule Ω A) (E : Submodule Ω B) : Prop :=
  ∀ f, e f ∈ E ↔ f ∈ D
theorem Linear.rank (h : Linear e) (t : Carries e D E) :
    Module.finrank Ω D = Module.finrank Ω E := by
  let g : D ≃+ E :=
    { toFun := fun x => ⟨e x,(t _).mpr x.property⟩
      invFun := fun y => ⟨e.symm y,(t _).mp (by rw [e.apply_symm_apply];exact y.property)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply _)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply _)
      map_add' := fun x y => Subtype.ext (map_add e _ _) }
  unfold Module.finrank
  congr 1
  refine rank_eq_of_equiv_equiv rotate g rotate.bijective ?_
  intro r m
  apply Subtype.ext
  change e (r • (m:A)) = rotate r • e (m:A)
  rw [Algebra.smul_def,Algebra.smul_def,map_mul,h]
def image (e : A ≃+* B) (I : Ideal A) := I.comap e.symm
theorem mem_image (e : A ≃+* B) (I : Ideal A) (x : A) :
    e x ∈ image e I ↔ x ∈ I := by rw [image,Ideal.mem_comap,e.symm_apply_apply]
theorem Linear.col (h : Linear e) (t : Carries e D E) (I : Ideal A) :
    Multi.col I D = Multi.col (image e I) E := by
  let J := image e I
  have he : J = Ideal.map e I := Ideal.comap_symm e
  let u := Ideal.quotientEquiv I J e he
  have hu (f : A) : u (Ideal.Quotient.mk I f) = Ideal.Quotient.mk J (e f) :=
    Ideal.quotientEquiv_mk I J e he f
  have hl : Linear u := by
    intro a
    change u (Ideal.Quotient.mk I (algebraMap Ω A a)) = Ideal.Quotient.mk J (algebraMap Ω B (rotate a))
    rw [hu,h]
  unfold Multi.col
  congr 1
  apply hl.rank
  intro z
  constructor
  · rintro ⟨x,hx,hz⟩
    refine ⟨e.symm x,(t _).mp (by rw [e.apply_symm_apply];exact hx),u.injective ?_⟩
    change u (Ideal.Quotient.mk I (e.symm x)) = u z
    rw [hu,e.apply_symm_apply]
    exact hz
  rintro ⟨x,hx,rfl⟩
  exact ⟨e x,(t _).mpr hx,(hu x).symm⟩
end Iris71.Geo.Echo
end
end

/- IrisEchoDimension -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
open Filter
variable {σ : Type} [Finite σ]
local notation "W" => MvPolynomial σ Ω
theorem dimension {e : W ≃+* W} (h : Linear e)
    (ht : ∀ f, (e f).totalDegree = f.totalDegree) (P : Ideal W) :
    dim P = dim (image e P) := by
  have hd : ∀ᶠ m : ℕ in atTop, (affineHilbertPolynomial P).eval (m:ℚ) =
      (affineHilbertPolynomial (image e P)).eval (m:ℚ) := by
    filter_upwards [eventually_eval_affineHilbertPolynomial P,
      eventually_eval_affineHilbertPolynomial (image e P)] with m hm hn
    rw [hm,hn]
    have hu : Carries e (restrictTotalDegree σ Ω m) (restrictTotalDegree σ Ω m) := by
      intro f
      rw [mem_restrictTotalDegree,ht,mem_restrictTotalDegree]
    have hh := congrArg (Int.cast (R:=ℚ)) (h.col hu P)
    unfold Multi.col at hh
    rw [Int.cast_natCast,Int.cast_natCast] at hh
    exact hh
  exact le_antisymm (Polynomial.natDegree_le_of_eventually_eval_natCast_le
    (eventually_eval_affineHilbertPolynomial_nonneg P) (hd.mono (fun _ h => h.le))).1
    (Polynomial.natDegree_le_of_eventually_eval_natCast_le
      (eventually_eval_affineHilbertPolynomial_nonneg _) (hd.mono (fun _ h => h.ge))).1
theorem linear_twist : Linear twist := twist_const
theorem total_map (f : W) : (MvPolynomial.map rotate.toRingHom f).totalDegree = f.totalDegree := by
  rw [totalDegree,support_map_of_injective _ rotate.toRingHom.injective,←totalDegree]
theorem total_twist (F : R) : (twist F).totalDegree = F.totalDegree :=
  (totalDegree_renameEquiv rev (MvPolynomial.map rotate.toRingHom F)).trans (total_map F)
theorem dimension_twist (P : Ideal R) : dim P = dim (image twist P) :=
  dimension linear_twist total_twist P
abbrev part (σ : Type) := MvPolynomial.mapEquiv σ rotate
theorem dimension_part (P : Ideal W) : dim P = dim (image (part σ) P) :=
  dimension (e:=part σ) (fun _ => map_C ..) total_map P
end Iris71.Geo.Echo
end
end

/- IrisEchoMultiply -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {A B C D : System} {P : Ideal R}
theorem one : Carries twist 1 1 := by
  intro f
  rw [Submodule.mem_one,Submodule.mem_one]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨rotate.symm a,twist.injective (by rw [linear_twist,rotate.apply_symm_apply,ha])⟩
  rintro ⟨a,rfl⟩
  exact ⟨rotate a,(linear_twist a).symm⟩
theorem Carries.back (h : Carries twist A B) (f : R) (hf : f ∈ B) : twist.symm f ∈ A :=
  (h _).mp (by rw [twist.apply_symm_apply];exact hf)
theorem Carries.mul (h : Carries twist A B) (g : Carries twist C D) : Carries twist (A*C) (B*D) := by
  intro f
  constructor
  · intro hf
    rw [← twist.symm_apply_apply f]
    apply Submodule.mul_induction_on (M:=B) (N:=D) (C:=fun x => twist.symm x ∈ A*C) hf
    · intro x hx y hy
      rw [map_mul]
      exact Submodule.mul_mem_mul (h.back x hx) (g.back y hy)
    intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  intro hf
  apply Submodule.mul_induction_on (M:=A) (N:=C) (C:=fun x => twist x ∈ B*D) hf
  · intro x hx y hy
    rw [map_mul]
    exact Submodule.mul_mem_mul ((h _).mpr hx) ((g _).mpr hy)
  intro x y hx hy
  rw [map_add]
  exact Submodule.add_mem _ hx hy
theorem Carries.pow (h : Carries twist A B) (n : ℕ) : Carries twist (A^n) (B^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h
theorem power_product {ι : Type} [Fintype ι] {U V : ι → System}
    (h : ∀ i, Carries twist (U i) (V i)) (d : G ι) :
    Carries twist (piece U d) (piece V d) := by
  classical
  unfold Multi.piece
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.prod_empty];exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact ((h i).pow (d i)).mul ih
def Same (f g : System → ℤ) := ∀ A B, Carries twist A B → f A = g B
theorem Same.shift {f g : System → ℤ} (h : Same f g) (t : Carries twist A B) :
    Same (Multi.move A f) (Multi.move B g) := fun _ _ s =>
  congrArg₂ (· - ·) (h _ _ (s.mul t)) (h _ _ s)
theorem base (P : Ideal R) : Same (Multi.col P) (Multi.col (image twist P)) :=
  fun _ _ t => linear_twist.col t P
end Iris71.Geo.Echo
end
end

/- IrisEchoMixed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {A B C D E H : System} {P : Ideal R}
theorem standard_turn : Carries twist (standard (Fin 5) Ω) (standard (Fin 5) Ω) := by
  intro f
  rw [standard,mem_restrictTotalDegree,total_twist,mem_restrictTotalDegree]
theorem mixed_three (hd : dim P = 3) (h : Carries twist A D) (g : Carries twist B E)
    (t : Carries twist C H) (hl : ProperList [A,B,C]) (hr : ProperList [D,E,H]) :
    mixed P [A,B,C] = mixed (image twist P) [D,E,H] := by
  have he : ∀ i, Carries twist (canon [A,B,C] i) (canon [D,E,H] i) := by
    rintro (_|i)
    · exact standard_turn
    change Fin 3 at i
    fin_cases i
    · exact h
    · exact g
    exact t
  obtain ⟨u,hu⟩ := symbol_fixed (I:=P) (canon_valid hl)
    (fun _ hm => canon_mem hm) hd.le
  obtain ⟨v,hv⟩ := symbol_fixed (I:=image twist P) (canon_valid hr)
    (fun _ hm => canon_mem hm) ((dimension_twist P).symm.trans hd).le
  have hw := (((base P).shift h).shift g).shift t _ _ (power_product he (u ⊔ v))
  unfold mixed
  exact_mod_cast ((hu _ le_sup_left).symm.trans (hw.trans (hv _ le_sup_right)))
theorem twist_index (F : R) : wt (idxF slots) (twist F) = wt (idxF slots) F := by
  unfold wt
  rw [twist_apply,support_rename_of_injective rev.injective,
    support_map_of_injective _ rotate.toRingHom.injective,Finset.sup_image]
  apply Finset.sup_congr rfl
  intro m _
  change Finsupp.mapDomain rev m (rev 1) + 2*Finsupp.mapDomain rev m (rev 2) = m 1+2*m 2
  simp only [Finsupp.mapDomain_apply_of_injective rev.injective]
theorem box_turn (d w a b : ℕ) :
    Carries twist (boxSpace slots Ω d w ![a,b]) (boxSpace slots Ω d w ![b,a]) := by
  intro f
  simp only [box_mem,Fin.forall_fin_two,seed_wt,twist_index]
  change planeX (twist f) ≤ d ∧ _ ∧ planeA (twist f) ≤ b ∧ planeB (twist f) ≤ a ↔
    planeX f ≤ d ∧ _ ∧ planeA f ≤ a ∧ planeB f ≤ b
  rw [twist_width,show planeA (twist f) = planeB f from twist_deg f 4,
    show planeB (twist f) = planeA f from twist_deg f 3]
  tauto
theorem jets : Carries twist «Y» «Y» := box_turn _ _ _ _
theorem first : Carries twist S T := box_turn _ _ _ _
theorem second : Carries twist T S := box_turn _ _ _ _
theorem degree_g (hd : dim P = 3) : degreeG (image twist P) = degreeG P := by
  have h₁ : ProperList [«Y»,S,T] := ((proper1 T_good).cons S_good).cons jet_good
  have h₂ : ProperList [«Y»,T,S] := ((proper1 S_good).cons T_good).cons jet_good
  unfold degreeG
  rw [mixed_three hd jets first second h₁ h₂,
    mixed_perm h₁ ((dimension_twist P).symm.trans hd).le
      ((List.Perm.swap _ _ []).cons «Y»)]
theorem degree_i (hd : dim P = 3) : degreeI (image twist P) = degreeJ P := by
  unfold degreeI degreeJ
  rw [mixed_three hd jets jets second (((proper1 T_good).cons jet_good).cons jet_good)
    (((proper1 S_good).cons jet_good).cons jet_good)]
theorem degree_j (hd : dim P = 3) : degreeJ (image twist P) = degreeI P := by
  unfold degreeI degreeJ
  rw [mixed_three hd jets jets first (((proper1 S_good).cons jet_good).cons jet_good)
    (((proper1 T_good).cons jet_good).cons jet_good)]
end Iris71.Geo.Echo
end
end

/- IrisEchoParent -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R}
theorem jet_compat (f : JetRing) : fromJet (part _ f) = twist (fromJet f) := by
  change rename _ (MvPolynomial.map rotate.toRingHom f) =
    twist (rename _ f)
  rw [twist_apply,map_rename,rename_rename]
  congr 2
  funext i
  fin_cases i <;> rfl
theorem jet_image (P : Ideal R) : jetIdeal (image twist P) = image (part (Fin 3)) (jetIdeal P) := by
  ext f
  obtain ⟨f,rfl⟩ := (part (Fin 3)).surjective f
  rw [mem_image]
  change fromJet (part _ f) ∈ image twist P ↔ fromJet f ∈ P
  rw [jet_compat,mem_image]
abbrev flip : Equiv.Perm (Fin 2) := Equiv.swap 0 1
theorem seed_compat (f : MvPolynomial (Fin 2) Ω) :
    rename (seedSlot slots) (rename flip (part _ f)) =
      twist (rename (seedSlot slots) f) := by
  change rename _ (rename _ (MvPolynomial.map rotate.toRingHom f)) =
    twist (rename _ f)
  rw [twist_apply,map_rename,rename_rename,rename_rename]
  congr 2
  funext i
  fin_cases i <;> rfl
theorem seed_image (hp : seedIdeal P = ⊥) : seedIdeal (image twist P) = ⊥ := by
  apply bot_unique
  intro f hf
  obtain ⟨u,rfl⟩ := (renameEquiv Ω flip).surjective f
  obtain ⟨f,rfl⟩ := (part (Fin 2)).surjective u
  change rename _ (rename flip (part _ f)) ∈ image twist P at hf
  rw [seed_compat,mem_image] at hf
  have hz : f ∈ seedIdeal P := hf
  rw [hp,Ideal.mem_bot] at hz
  rw [Ideal.mem_bot,hz,map_zero,map_zero]
theorem twist_derivative (i : Fin 5) (f : R) :
    pderiv (rev i) (twist f) = twist (pderiv i f) := by
  rw [twist_apply,twist_apply,pderiv_rename rev.injective,pderiv_map]
theorem parent (hp : Parent P false) : Parent (image twist P) false := by
  refine ⟨hp.prime.comap _,(dimension_twist P).symm.trans hp.size,seed_image hp.seeds,?_,?_,?_⟩
  · intro a ha
    obtain ⟨b,rfl⟩ := rotate.surjective a
    apply hp.value b
    rw [← mem_image twist P,map_sub,twist_const,twist_var]
    exact ha
  · rw [jet_image,←dimension_part]
    exact hp.jets
  obtain ⟨f,hf,hh⟩ : OneLight P := hp.light
  change OneLight _
  refine ⟨twist f,(mem_image _ _ _).mpr hf,?_⟩
  rw [← mem_image twist P,← mem_image twist P,← twist_derivative,← twist_derivative] at hh
  exact hh.symm
end Iris71.Geo.Echo
end
end

/- IrisEchoCyl -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
theorem to_base (hf : planeB F = 0) : ∃ f, Last.incl Ω 4 f = F := by
  apply exists_rename_eq_of_vars_subset_range F Fin.castSucc (Fin.castSucc_injective 4)
  intro i hi
  have h : i ≠ 4 := by rintro rfl;exact (mem_vars_iff_degreeOf_ne_zero.mp hi) hf
  exact ⟨i.castPred (by exact h),by simp⟩
theorem via_base {P : Ideal R} (hf : planeB F = 0) :
    F ∈ RingHom.ker (Last.atZero (Last.base P)) ↔ F ∈ P := by
  obtain ⟨f,rfl⟩ := to_base hf
  change f ∈ Last.base (RingHom.ker (Last.atZero (Last.base P))) ↔ f ∈ Last.base P
  rw [Last.atZero_comap]
theorem raw_free (u : Fits H x y a 0) :
    planeB (includeRaw H) = 0 ∧ planeB (includeRaw (Flow.slope H)) = 0 ∧
      planeB (includeRaw (Flow.move H)) = 0 := by
  have hv {G : Raw} {m n : ℕ} (w : Fits G m n a 0) : degreeOf 4 G = 0 :=
    Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun i hi => (w i hi).2.2.2.2)
  have hD : degreeOf 4 (Flow.slope H) = 0 := by
    rw [Flow.slope,two_mul]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le ..).trans
      (max_le (hv u.vertical).le (hv u.vertical).le))
  simp only [planeB,raw_var]
  refine ⟨hv u,hD,?_⟩
  rw [Flow.move]
  apply Nat.eq_zero_of_le_zero
  exact (degreeOf_add_le ..).trans (max_le (hv u.drift).le
    ((degreeOf_mul_le ..).trans (by rw [hD,degreeOf_X_of_ne (by decide : (4:Fin 5) ≠ 2)])))
theorem vertical_head (p : PlaneLaw P F d) (b : InGraph P F H) (hb : planeB F = 0) :
    P ≤ RingHom.ker (Last.atZero (Last.base P)) := by
  let J := RingHom.ker (Last.atZero (Last.base P))
  have hp : (Last.base P).IsPrime := b.graph.prime.comap _
  have hj : J.IsPrime := RingHom.ker_isPrime _
  obtain ⟨hu,hd,hm⟩ := raw_free (show Fits H _ _ _ 0 by simpa only [hb] using b.lift.fits p.free)
  intro f hf
  obtain ⟨n,A,B,he⟩ := b.graph.eliminate hf
  have hh : f*(includeRaw (Flow.slope H))^n ∈ J := by
    rw [← map_pow,he]
    exact J.add_mem (J.mul_mem_left A ((via_base hm).mpr b.graph.law))
      (J.mul_mem_left B ((via_base hu).mpr b.graph.main))
  exact (hj.mem_or_mem hh).resolve_right
    (fun h => b.graph.live ((via_base hd).mp (hj.mem_of_pow_mem n h)))
theorem base_dim (h : Parent P false) (p : PlaneLaw P F d) (b : InGraph P F H)
    (hb : planeB F = 0) : dim (Last.base P) = 2 := by
  have hp : (Last.base P).IsPrime := h.prime.comap _
  have hj := RingHom.ker_isPrime (Last.atZero (Last.base P))
  have hd := Last.base_step h.prime
  have he := h.size
  by_contra hn
  have hu := prime_eq_of_dim h.prime hj.ne_top (vertical_head p b hb)
    (by rw [Last.atZero_dim hp];omega)
  have ht : v 4 ∈ P := by
    rw [hu,RingHom.mem_ker,Last.atZero_eq]
    change Polynomial.eval 0 (Last.axes _ (v (Fin.last 4))) = 0
    rw [Last.axes_t,Polynomial.eval_X]
  have h₀ : v 1 ∈ seedIdeal P := by rw [seedIdeal,Ideal.mem_comap,rename_X];exact ht
  rw [h.seeds,Ideal.mem_bot] at h₀
  exact MvPolynomial.X_ne_zero _ h₀
end Iris71.Geo.Echo
end
end

/- IrisEchoSamples -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
abbrev Four := MvPolynomial (Fin 4) Ω
abbrev jetsToFour := Last.incl Ω 3
abbrev fourToFive := Last.incl Ω 4
theorem compose : fourToFive.comp jetsToFour = fromJet := by
  ext i
  simp only [AlgHom.comp_apply,fourToFive,jetsToFour,Last.incl,fromJet,rename_X]
  fin_cases i <;> rfl
theorem twice (P : Ideal R) : Last.base (Last.base P) = jetIdeal P := by
  ext f
  change fourToFive.comp jetsToFour f ∈ P ↔ fromJet f ∈ P
  rw [compose]
theorem expand (u : R) :
    u = ∑ i ∈ (Last.roll Ω 4 u).support, fourToFive ((Last.roll Ω 4 u).coeff i) * v 4^i := by
  apply (Last.roll Ω 4).injective
  rw [map_sum]
  have ht : Last.roll Ω 4 (v 4) = Polynomial.X := Last.roll_X
  simp only [map_mul,map_pow,ht,fourToFive,Last.incl,Last.roll_rename]
  exact Polynomial.as_sum_support_C_mul_X_pow _
theorem omits (u : Four) : planeB (fourToFive u) = 0 := by
  by_contra hn
  obtain ⟨i,_,he⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr hn)
  fin_cases i <;> revert he <;> decide
variable {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
theorem samples (hp : Parent P false) (hd : dim (Last.base P) = 2)
    (p : Packet72 g s t h) (q : Tuning72 c h) (hs : Γ ⊆ t) (hΓ : On g s P Γ) :
    On g s (image twist P) Γ := by
  intro z hz u hu
  obtain ⟨u,rfl⟩ := twist.surjective u
  rw [mem_image] at hu
  have hc := Last.cylinder_of_dim hp.prime (by rw [hp.size,hd];decide)
  have hv := (Last.cylinder_mem u).mp (show u ∈ Last.cyl (Last.base P) by rw [hc];exact hu)
  rw [expand u,map_sum,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_mul,map_mul,evaluated p ⟨q.low,q.high⟩ (hs hz) _ (omits _),hΓ z hz _ (hv i),map_zero,zero_mul]
end Iris71.Geo.Echo
end
end

/- IrisEchoFloor -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
theorem twice_carry (A : Submodule Ω JetRing) :
    carry fourToFive (carry jetsToFour A) = jetCarry A := by
  rw [carry,carry,← Submodule.map_comp,jetCarry,carry,← compose]
  rfl
theorem floor (hp : Parent P false) (hd : dim (Last.base P) = 2)
    {f : JetRing} {b : ℕ} (j : JetLaw P f b a) :
    ¬ PowersFree jetsToFour (Last.base P) (a+1) 3 := by
  intro h
  have hc : (Last.base P).IsPrime := hp.prime.comap _
  have he : dim (Last.base P) = dim ((Last.base P).comap jetsToFour) := by
    change _ = dim (Last.base (Last.base P))
    rw [twice,hd]
    exact (show dim (jetIdeal P) = 2 from hp.jets).symm
  obtain ⟨d,hu,hq⟩ := projection_floor hc jetsToFour he h
  let A := standard (Fin 3) Ω
  let B := carry jetsToFour A
  let D := jetCarry A
  have ha : Good A := standard_good ..
  have hb : Good B := carry_good _ ha
  have hD : Good D := carry_good _ ha
  have ht := hq [A,A] (((show ProperList [] by simp [ProperList]).cons ha).cons ha) (by rw [← he,hd];exact le_rfl)
  change mixed (Last.base P) [B,B] = (d:ℚ)*mixed (Last.base (Last.base P)) [A,A] at ht
  rw [twice] at ht
  have hm := Last.cylinder_bound hp.prime (by rw [hd,hp.size])
    (((show ProperList [] by simp [ProperList]).cons hb).cons hb) (show dim (Last.base P) ≤ 2 from hd.le)
  change mixed (Last.base P) [B,B] ≤ mixed P [Last.ray Ω 4,
    carry fourToFive (carry jetsToFour A),carry fourToFive (carry jetsToFour A)] at hm
  have hr : Last.ray Ω 4 = T := T_varied.symm
  rw [ht,hr,twice_carry,
    mixed_perm (I:=P) ((repeat_pair hD hD).cons T_good) hp.size.le
      ((List.Perm.swap _ _ [D]).trans ((List.Perm.swap _ _ []).cons D)),
    j.second _ _ ha ha] at hm
  have hh := deg_positive (hp.prime.comap fromJet).ne_top ha (standard_ample _ _)
  change 0 < deg (jetIdeal P) A at hh
  rw [deg,show dim (jetIdeal P) = 2 from hp.jets] at hh
  have hl : a < d := hu
  exact (mul_lt_mul_of_pos_right (Nat.cast_lt (α:=ℚ) |>.mpr hl) hh).not_ge hm
end Iris71.Geo.Echo
end
end

/- IrisEchoRelation -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
open Finset
variable {r : Fin (a+1) → JetRing}
def test (r : Fin (a+1) → JetRing) (j : Fin 5) :=
  ∑ i, fromJet (r i) * v j ^ i.val
theorem exists_test (hp : Parent P false) (hd : dim (Last.base P) = 2)
    {f : JetRing} {b : ℕ} (j : JetLaw P f b a) :
    ∃ r : Fin (a+1) → JetRing, test r 3 ∈ P ∧ ∃ i, r i ∉ jetIdeal P := by
  have h := floor hp hd j
  unfold PowersFree at h
  push Not at h
  obtain ⟨r,hr,i,hi⟩ := h
  refine ⟨r,?_,i,?_⟩
  · change fourToFive _ ∈ P at hr
    rw [map_sum] at hr
    simpa only [test,map_mul,map_pow,←AlgHom.comp_apply,compose,
      show fourToFive (v 3) = v 3 from rename_X ..] using hr
  change r i ∉ Last.base (Last.base P) at hi
  rwa [twice] at hi
theorem lifted_coeff (r : Fin (a+1) → JetRing) (i : Fin (a+1)) :
    (Last.roll Ω 4 (test r 4)).coeff i.val = jetsToFour (r i) := by
  have hx : Last.roll Ω 4 (v 4) = Polynomial.X := Last.roll_X
  have hh (u : JetRing) : Last.roll Ω 4 (fromJet u) = Polynomial.C (jetsToFour u) := by
    rw [← compose,AlgHom.comp_apply,fourToFive,Last.incl,Last.roll_rename]
  simp only [test,map_sum,map_mul,map_pow,hx,hh,Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  rw [sum_eq_single i]
  · simp
  · intro j _ he
    simp [Fin.val_ne_of_ne he,Fin.val_ne_of_ne he.symm]
  simp
theorem independent (hp : Parent P false) (hd : dim (Last.base P) = 2)
    (h : ∃ i, r i ∉ jetIdeal P) : test r 4 ∉ P := by
  intro hu
  rw [← Last.cylinder_of_dim hp.prime (by rw [hp.size,hd];decide),Last.cylinder_mem] at hu
  obtain ⟨i,hi⟩ := h
  rw [← twice] at hi
  exact hi (by change jetsToFour (r i) ∈ Last.base P;simpa only [lifted_coeff] using hu i.val)
theorem test_flip (r : Fin (a+1) → JetRing) (j : Fin 5) :
    twist (test r j) = test (part _ ∘ r) (rev j) := by
  simp only [test,map_sum,map_mul,map_pow,twist_var,Function.comp_apply,jet_compat]
end Iris71.Geo.Echo
end
end
/- IrisEchoSeparate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
variable {Q : Ideal R}
theorem separate (hp : Parent P false) (hq : Parent Q false)
    (he : jetIdeal P ≠ jetIdeal Q) (i : Fin 5) (a : ℕ) :
    ∃ r : Fin (a+1) → JetRing, test r i ∈ P ∧ test r i ∉ Q := by
  have hn : ¬ jetIdeal P ≤ jetIdeal Q := fun h => he (prime_eq_of_dim
    (hp.prime.comap fromJet) (hq.prime.comap fromJet).ne_top h
    ((show dim (jetIdeal P) = 2 from hp.jets).trans
      (show dim (jetIdeal Q) = 2 from hq.jets).symm).le)
  obtain ⟨f,hf,hh⟩ := Set.not_subset.mp (show ¬ (jetIdeal P : Set JetRing) ⊆ jetIdeal Q from hn)
  refine ⟨fun k => if k = 0 then f else 0,?_⟩
  have ht : test (a:=a) (fun k => if k = 0 then f else 0) i = fromJet f := by
    unfold test
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [hj]
    simp
  rw [ht]
  exact ⟨hf,hh⟩
theorem opposites (hp : Parent P false) (hd : dim (Last.base P) = 2)
    {f : JetRing} {b : ℕ} (j : JetLaw P f b a) :
    (∃ r : Fin (a+1) → JetRing, test r 3 ∈ P ∧ test r 3 ∉ image twist P) ∧
    (∃ r : Fin (a+1) → JetRing, test r 4 ∈ image twist P ∧ test r 4 ∉ P) := by
  by_cases he : jetIdeal P = jetIdeal (image twist P)
  · obtain ⟨r,hr,i,hi⟩ := exists_test hp hd j
    constructor
    · let w := (part (Fin 3)).symm ∘ r
      have hw : test r 3 = twist (test w 4) := by
        rw [test_flip,show part _ ∘ w = r by funext k;exact (part _).apply_symm_apply _]
        rfl
      refine ⟨r,hr,?_⟩
      rw [hw,mem_image]
      apply independent hp hd
      refine ⟨i,fun h => hi ?_⟩
      rw [he,jet_image]
      exact h
    refine ⟨part _ ∘ r,?_,independent hp hd ⟨i,?_⟩⟩
    · rw [show (4:Fin 5) = rev 3 by decide,← test_flip,mem_image]
      exact hr
    rw [he,jet_image,Function.comp_apply,mem_image]
    exact hi
  exact ⟨separate hp (parent hp) he _ _,separate (parent hp) hp (Ne.symm he) _ _⟩
end Iris71.Geo.Echo
end
end

/- IrisEchoCharge -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
variable {A : System} {i : Fin 5}
theorem jet_cap (f : JetRing) {n : ℕ}
    (hn : wt (jetF slots) (fromJet f)+wt (idxF slots) (fromJet f) ≤ n) :
    fromJet f ∈ «Y»^n := by
  rw [«Y»,show 28896=2*14448 from rfl,box_power_eq slots (by decide : 2*14448 ≤ 88024),
    box_mem slots]
  refine ⟨by omega,by omega,fun i => ?_⟩
  rw [seed_wt]
  fin_cases i
  · exact (fixed_jet f).1.le.trans (Nat.zero_le _)
  exact (fixed_jet f).2.le.trans (Nat.zero_le _)
theorem test_cost (r : Fin (a+1) → JetRing) (h : Good A) (hi : v i ∈ A) :
    ∃ n : ℕ, test r i ∈ «Y»^n * A^a := by
  let u (j : Fin (a+1)) := wt (jetF slots) (fromJet (r j))+wt (idxF slots) (fromJet (r j))
  refine ⟨Finset.univ.sup u,Submodule.sum_mem _ (fun j hj => ?_)⟩
  exact Submodule.mul_mem_mul (jet_cap _ (Finset.le_sup (f:=u) hj))
    (power_inc h.1 (show j.val ≤ a from Nat.le_of_lt_succ j.isLt) (A.pow_mem_pow hi _))
theorem fee_left (hp : Parent P false) (hz : degreeI P = 0) (n a : ℕ) :
    mixed P [«Y»^n*T^a,«Y»,S] = a*(degreeG P*88024) := by
  have h := repeat_pair jet_good S_good
  rw [mixed_mul h hp.size.le (jet_good.pow n) (T_good.pow a),
    mixed_pow h hp.size.le jet_good,mixed_pow h hp.size.le T_good,
    mixed_perm (h.cons T_good) hp.size.le
      ((List.Perm.swap _ _ [S]).trans ((List.Perm.swap _ _ []).cons «Y»))]
  unfold degreeG
  unfold degreeI at hz
  exact by rw [(div_eq_zero_iff.mp hz).resolve_right (by norm_num)];ring
theorem fee_right (hp : Parent P false) (hz : degreeJ P = 0) (n a : ℕ) :
    mixed P [«Y»^n*S^a,«Y»,T] = a*(degreeG P*88024) := by
  have h := repeat_pair jet_good T_good
  rw [mixed_mul h hp.size.le (jet_good.pow n) (S_good.pow a),
    mixed_pow h hp.size.le jet_good,mixed_pow h hp.size.le S_good,
    mixed_perm (h.cons S_good) hp.size.le (List.Perm.swap _ _ [T])]
  unfold degreeG
  unfold degreeJ at hz
  exact by rw [(div_eq_zero_iff.mp hz).resolve_right (by norm_num)];ring
end Iris71.Geo.Echo
end
end

/- IrisEchoList -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
open Finset
open scoped Classical
variable {L : List (Ideal R)} {U : Finset (Ideal R)} {A B : System} {y : ℚ}
theorem subsum {ι : Type} {s : List ι} {t : Finset ι} {f : ι → ℚ}
    (h : ∀ i ∈ t, i ∈ s) (hn : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ t, f i ≤ (s.map f).sum := by
  induction s generalizing t with
  | nil =>
    have : t = ∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => by simpa using h i hi)
    simp [this]
  | cons i s ih =>
    have ht : ∀ j ∈ s, 0 ≤ f j := fun j hj => hn _ (List.mem_cons_of_mem i hj)
    rw [List.map_cons,List.sum_cons]
    by_cases hi : i ∈ t
    · rw [←add_sum_erase t _ hi]
      apply add_le_add (le_refl _) (ih _ ht)
      intro j hj
      have hh := mem_erase.mp hj
      exact (List.mem_cons.mp (h _ hh.2)).resolve_left hh.1
    refine le_trans (ih ?_ ht) (le_add_of_nonneg_left (hn i (by simp)))
    intro j hj
    exact (List.mem_cons.mp (h _ hj)).resolve_left (by rintro rfl;exact hi hj)
theorem list_fee (q : Divisor P F 2 L) (ht : ∀ C ∈ U, C ∈ L)
    (ha : Good A) (hb : Good B) (hf : F ∈ B)
    (he : mixed P [B,«Y»,A] = y*(degreeG P*88024)) :
    (∑ C ∈ U, mixed C [«Y»,A]/88024) ≤ y*degreeG P := by
  have h := (subsum ht (f:=fun C => mixed C [«Y»,A]) (fun C h =>
    mixed_nonneg (repeat_pair jet_good ha) (q.has C h).2.2.2.le)).trans
      (q.globals _ _ (repeat_pair jet_good ha) rfl hb hf)
  rw [he] at h
  rw [←Finset.sum_div]
  linarith only [h]
def Joint (P Q M : Ideal R) : Prop := M.IsPrime ∧ P ⊔ Q ≤ M ∧ 2 ≤ dim M
theorem captured {Q M : Ideal R} (hp : Parent P false) (q : Divisor P F 2 L)
    (he : F ∈ Q) (hn : F ∉ P) (hh : Joint P Q M) :
    M ∈ L := by
  obtain ⟨hm,hl,hd⟩ := hh
  obtain ⟨h₁,h₂⟩ := sup_le_iff.mp hl
  apply q.full M hm h₁ (h₂ he)
  have hu : ¬ 3 ≤ dim M := fun h =>
    hn ((prime_eq_of_dim hp.prime hm.ne_top h₁ (hp.size.le.trans h)) ▸ h₂ he)
  omega
end Iris71.Geo.Echo
end
end

/- IrisEchoLedger -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
open Finset
open scoped Classical
structure Ledger (P Q : Ideal R) (u : ℕ) (U : Finset (Ideal R)) : Prop where
  has : ∀ M ∈ U, M.IsPrime ∧ P ⊔ Q ≤ M ∧ dim M = 2
  all : ∀ M, Joint P Q M → M ∈ U
  left : ∑ M ∈ U, surfaceH M ≤ u*degreeG P
  right : ∑ M ∈ U, surfaceJ M ≤ u*degreeG P
theorem ledger (hp : Parent P false) (hd : dim (Last.base P) = 2)
    (hi : degreeI P = 0) {f : JetRing} {b : ℕ} (j : JetLaw P f b a) :
    ∃ U, Ledger P (image twist P) a U := by
  obtain ⟨⟨u,hu,hu'⟩,w,hw,hw'⟩ := opposites hp hd j
  have hq := parent hp
  obtain ⟨L,hL⟩ := proper_cut hp.prime hw' (show dim P = 2+1 from hp.size)
  obtain ⟨K,hK⟩ := proper_cut hq.prime hu' (show dim (image twist P) = 2+1 from hq.size)
  let U := L.toFinset ∩ K.toFinset
  have h₀ (M : Ideal R) : M ∈ U ↔ M ∈ L ∧ M ∈ K := by simp [U]
  refine ⟨U,?_,?_,?_,?_⟩
  · intro M hm
    obtain ⟨h,h'⟩ := (h₀ _).mp hm
    obtain ⟨h₁,h₂,_,h₄⟩ := hL.has _ h
    exact ⟨h₁,sup_le h₂ (hK.has _ h').2.1,h₄⟩
  · intro M hm
    have hn : Joint (image twist P) P M := by rwa [Joint,sup_comm]
    exact (h₀ _).mpr ⟨captured hp hL hw hw' hm,captured hq hK hu hu' hn⟩
  · obtain ⟨n,hn⟩ := test_cost w T_good
      (show v 4 ∈ T by rw [T_varied];exact varied_var _)
    exact list_fee hL (fun M hm => ((h₀ M).mp hm).1) S_good
      ((jet_good.pow n).mul (T_good.pow a)) hn (fee_left hp hi n a)
  obtain ⟨n,hn⟩ := test_cost u S_good
    (show v 3 ∈ S by rw [S_varied];exact varied_var _)
  have ht := list_fee hK (fun M (hm : M ∈ U) => ((h₀ M).mp hm).2) T_good
    ((jet_good.pow n).mul (S_good.pow a)) hn (fee_right hq ((degree_j hp.size).trans hi) n a)
  rw [degree_g hp.size] at ht
  exact ht
end Iris71.Geo.Echo
end
end

/- IrisEchoBranch -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
variable {M : Ideal R}
theorem cylinder_not_graph (J : Ideal Four) (h : J.IsPrime) (n : ℕ) :
    v 3 ^ n-v 4 ∉ Last.cyl J := by
  intro hn
  have hh : Last.axes J (v 3 ^ n-v 4) = 0 := hn
  have h₀ : (v 3 : R) = fourToFive (v 3) := by rw [fourToFive,Last.incl,rename_X];rfl
  have h₁ : Last.axes J (v 4) = Polynomial.X := Last.axes_t _
  rw [map_sub,map_pow,h₀,Last.axes_incl,h₁,sub_eq_zero,←map_pow] at hh
  exact Polynomial.X_ne_C _ hh.symm
theorem fixed_test (hp : Parent P false) (hd : dim (Last.base P) = 2) (hm : M.IsPrime)
    (hl : P ≤ M) (hs : dim M = 2) (hg : pEquation ∈ M)
    (f : R) (hf : planeB f = 0) : f ∈ M ↔ f ∈ P := by
  have hh : (Last.base M).IsPrime := hm.comap _
  have hu : dim M ≤ dim (Last.base M) := by
    by_contra! he
    exact cylinder_not_graph _ hh p7000 ((Last.cylinder_of_dim hm he).symm ▸ hg)
  obtain ⟨g,rfl⟩ := to_base hf
  change g ∈ Last.base M ↔ g ∈ Last.base P
  rw [prime_eq_of_dim (I:=Last.base P) (hp.prime.comap _) hh.ne_top
    (show Last.base P ≤ Last.base M from fun _ h => hl h) (by omega)]
theorem read_branch (hp : Parent P false) (hd : dim (Last.base P) = 2) (hm : M.IsPrime)
    (hl : P ≤ M) (hs : dim M = 2) (hg : pEquation ∈ M)
    (p : PlaneLaw P F d) (hb : planeB F = 0) : Branch M F ∧ Nonconstant M 3 := by
  have hw := fixed_test hp hd hm hl hs hg
  refine ⟨⟨p.prime,p.free,hb,fun f h h' => (hw f h').trans (p.test f h)⟩,?_⟩
  intro c hc
  apply seed_first hp.seeds c
  exact (hw _ (by
    apply Nat.eq_zero_of_le_zero
    exact (degreeOf_sub_le ..).trans (max_le (degreeOf_X_of_ne (by decide)).le
      (degreeOf_C ..).le))).mp hc
end Iris71.Geo.Echo
end
end

/- IrisEchoNotGraph -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
variable {M : Ideal R}
theorem different (p : PlaneLaw P F d) (ha : 1 ≤ planeA F) (hb : planeB F = 0) :
    twist F ∉ P := by
  intro hm
  have hw : MvPolynomial.degreeOf 2 (twist F) = 0 := (twist_deg F 2).trans p.free
  have ht : planeA (twist F) = 0 := (twist_deg F 4).trans hb
  have e := (p.test _ hw).mp hm
  have hh := var_dvd 3 e ((map_ne_zero_iff _ twist.injective).mpr p.prime.ne_zero)
  exact (not_le_of_gt ha) ((show planeA F ≤ planeA (twist F) from hh).trans_eq ht)
theorem echo_upper (hp : Parent P false) (p : PlaneLaw P F d)
    (ha : 1 ≤ planeA F) (hb : planeB F = 0)
    (hm : M.IsPrime) (hl : P ≤ M) (hz : twist F ∈ M) (hs : dim M = 2) :
    mixed M [frame 1 1,T] ≤ planeX F*((d:ℚ)*planeA F) := by
  have hw : MvPolynomial.degreeOf 2 (twist F) = 0 := (twist_deg F 2).trans p.free
  have ht : planeA (twist F) = 0 := (twist_deg F 4).trans hb
  have hu : planeY (twist F) = planeY F := twist_deg F 1
  have hh := slab_mem (twist_width F).le (hu.le.trans p.xy) hw ht.le
    (show planeB (twist F) ≤ planeA F from (twist_deg F 3).le)
  have he := repeat_pair (frame_good 1 1) T_good
  apply (component_cut hp.prime hp.size (different p ha hb) hm hs
    hl hz
    he rfl (slab_good ..) hh).trans
  rw [slab_mixed he hp.size.le le_rfl,reverse_zero hp (frame_good ..),p.second]
  simp
theorem avoids (hp : Parent P false) (hd : dim (Last.base P) = 2)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (ha : 1 ≤ planeA F) (hb : planeB F = 0) (hx : (planeX F:ℚ)*degreeJ P ≤ 570000000)
    (hm : M.IsPrime) (hl : P ≤ M) (hz : twist F ∈ M) (hs : dim M = 2) :
    pEquation ∉ M := by
  intro hg
  obtain ⟨b,h₀⟩ := read_branch hp hd hm hl hs hg p hb
  have hu := (b.lower hm hs h₀ (show v 3 ^ p7000 - v 4 ∈ M from hg)
    (by decide)).trans (echo_upper hp p ha hb hm hl hz hs)
  have hh := (mul_le_mul_of_nonneg_left (p.lowerJ hp.prime hp.size hv)
    (Nat.cast_nonneg (planeX F))).trans hx
  norm_num [p7000,θ] at hh hu
  linarith only [hu,hh]
end Iris71.Geo.Echo
end
end

/- IrisEchoSeed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
variable {M J : Ideal R} {L : List (Ideal R)}
theorem graph_jet_bound (hp : Parent P false) (k : Divisor P pEquation 2 L)
    (hm : M ∈ L) {A : System} (ha : Good A) : mixed M [A,S] ≤ mixed P [A,S,T] := by
  rw [←graph_seed hp.prime hp.size (seed_first hp.seeds) ha]
  exact (Geo.list_bound (f:=fun J => mixed J [A,S]) hm (fun J hj =>
    positive2 (k.has J hj).2.2.2.le ha S_good)).trans (graph_bound k hp.size ha S_good)
theorem graph_law (p : PlaneLaw P F 1) :
    put Ω p7000 (twist F) ∈ slab (planeX F) (planeY F)
      (planeA (put Ω p7000 (twist F))) 0 := by
  apply slab_mem ((put_width _ _).trans (twist_width F).le)
    ((put_degree (by decide : (1:Fin 5) < 3) _ _).trans (twist_deg F 1).le)
    _ le_rfl (put_free ..).le
  exact Nat.eq_zero_of_le_zero ((put_degree (by decide : (2:Fin 5) < 3) _ _).trans
    ((twist_deg F 2).trans p.free).le)
theorem line_budget (hp : Parent P false) (p : PlaneLaw P F 1) (k : Divisor P pEquation 2 L)
    (hm : M ∈ L) (hj : J.IsPrime) (hd : dim J = 1) (hl : M ≤ J) (hz : twist F ∈ J)
    (hs : Nonconstant M 3) (hu : twist F ∉ M) :
    lineN J ≤ Plane.area (planeX F) (planeY F) := by
  obtain ⟨hi,_,he,h₂⟩ := k.has M hm
  have he' : v 3 ^ p7000 - v 4 ∈ M := he
  have hh := component_cut hi h₂ (show put Ω p7000 (twist F) ∉ M from
    fun h => hu ((put_mem he' _).mp h)) hj hd hl ((put_mem (hl he') _).mpr hz)
    (proper1 S_good) rfl (slab_good ..) (graph_law p)
  rw [slab_mixed (proper1 S_good) h₂.le p.xy,first_square hi h₂ hs,Nat.cast_zero] at hh
  have hx := (graph_jet_bound hp k hm (frame_good 1 1)).trans_eq p.total
  have hy := (graph_jet_bound hp k hm axisU_good).trans_eq p.value
  have h₀ : (planeY F:ℚ) ≤ planeX F := by exact_mod_cast p.xy
  unfold lineN Plane.area
  norm_num at hx hy
  linarith only [hh,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (planeY F)),
    mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr h₀)]
end Iris71.Geo.Echo
end
end

/- IrisEchoData -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
structure Data (P : Ideal R) (F : R) : Prop where
  host : Parent P false
  base : dim (Last.base P) = 2
  plane : dim (planeIdeal P) = 3
  law : PlaneLaw P F 1
  first : 1 ≤ planeA F
  second : planeB F = 0
  slope : 1 ≤ planeY F
  small : planeX F ≤ 2100
  budget : (planeX F:ℚ)*degreeJ P ≤ 570000000
variable {J M : Ideal R}
theorem Data.proper (e : Data P F) (hm : M.IsPrime) (hl : P ⊔ image twist P ≤ M)
    (hs : dim M = 2) : pEquation ∉ M :=
  avoids e.host e.base e.plane e.law e.first e.second e.budget hm (sup_le_iff.mp hl).1
    ((sup_le_iff.mp hl).2 ((mem_image _ _ _).mpr e.law.mem)) hs
theorem Data.horizontal (e : Data P F) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : P ⊔ image twist P ≤ J) (he : pEquation ∈ J) :
    (∃ M, M.IsPrime ∧ Nonconstant M 3 ∧ Branch M F ∧ M ≤ J) ∧
      lineN J ≤ Plane.area (planeX F) (planeY F) ∧ lineN J < p7000 := by
  obtain ⟨L,hL⟩ := proper_cut e.host.prime (graph_proper e.host.seeds)
    (show dim P = 2+1 from e.host.size)
  obtain ⟨M,hm,h₀⟩ := div_hit hL e.host.prime e.host.size (graph_proper e.host.seeds) hj
    (sup_le_iff.mp hl).1 he
  obtain ⟨hp,hu,hg,hs⟩ := hL.has M hm
  obtain ⟨b,h⟩ := read_branch e.host e.base hp hu hs hg e.law e.second
  have hn : twist F ∉ M := fun hz =>
    avoids e.host e.base e.plane e.law e.first e.second e.budget hp hu hz hs hg
  have hh := line_budget e.host e.law hL hm hj hd h₀
    ((sup_le_iff.mp hl).2 ((mem_image _ _ _).mpr e.law.mem)) h hn
  refine ⟨⟨M,hp,h,b,h₀⟩,hh,hh.trans_lt ?_⟩
  have hx : (planeX F:ℚ) ≤ 2100 := by exact_mod_cast e.small
  have hy : (planeY F:ℚ) ≤ 2100 := by exact_mod_cast e.law.xy.trans e.small
  norm_num [p7000,Plane.area]
  linarith only [sq_nonneg (planeY F:ℚ),mul_le_mul hx hy (Nat.cast_nonneg _) (by norm_num)]
theorem Data.price (e : Data P F) : Plane.fee θ (planeX F) (planeY F) ≤ degreeG P := by
  simpa only [Plane.fee,Nat.cast_one,one_mul] using e.law.lowerG e.host.size
end Iris71.Geo.Echo
end
end

/- IrisEchoRoom -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
theorem Data.one (e : Data P F) : 1 ≤ degreeG P := e.law.one_le e.host.size e.slope
theorem Data.room (e : Data P F) {n : ℚ} (hn : n ≤ Plane.area (planeX F) (planeY F)) :
    Plane.Room θ (planeX F) (planeY F) n ((Plane.fee θ (planeX F) (planeY F)) / Plane.a θ) := by
  have hx := Nat.cast_nonneg (α:=ℚ) (planeX F)
  have hy := Nat.cast_nonneg (α:=ℚ) (planeY F)
  have hv : (planeY F:ℚ) ≤ planeX F := by exact_mod_cast e.law.xy
  have hf := hy.trans (Dual.slope.le_fee hv)
  have hp := Dual.slope.ap
  have hd : (Plane.fee θ (planeX F) (planeY F)) ≤ (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * Plane.a θ := le_of_eq (div_mul_cancel₀ _ hp.ne').symm
  refine ⟨Dual.slope.horizontal hx hy hd,Dual.slope.vertical hv hy hd,?_,?_⟩
  · apply le_of_mul_le_mul_right _ hp
    linarith only [Plane.area_square θ (planeX F) (planeY F),
      mul_le_mul_of_nonneg_right hd hf,mul_le_mul_of_nonneg_right hn hp.le,
      mul_nonneg hx hp.le,mul_nonneg hy hp.le]
  intro _
  apply le_of_mul_le_mul_right _ hp
  linarith only [Dual.slope.area_gap hx hy,mul_le_mul_of_nonneg_right hd hx,
    mul_le_mul_of_nonneg_right hn hp.le,mul_nonneg hx hp.le]
theorem Data.allowed (e : Data P F) : 1 ≤ (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ := by
  rw [le_div_iff₀ Dual.slope.ap,one_mul]
  have hh : (1:ℚ) ≤ planeY F := by exact_mod_cast e.slope
  have hx : (planeY F:ℚ) ≤ planeX F := by exact_mod_cast e.law.xy
  exact Dual.slope.a_le.trans (Dual.slope.lt.le.trans (hh.trans (Dual.slope.le_fee hx)))
theorem Data.rate (e : Data P F) {c : Phase} (hl : (c.L:ℚ) ≤ c.L₂ * Plane.a θ) :
    reciprocal (c.L₂ * degreeG P) ≤ reciprocal (c.L * ((Plane.fee θ (planeX F) (planeY F)) / Plane.a θ)) := by
  apply reciprocal_anti
  rw [←mul_div_assoc,div_le_iff₀ Dual.slope.ap]
  have ht := mul_le_mul_of_nonneg_left e.price (Nat.cast_nonneg (α:=ℚ) c.L)
  linarith only [ht,mul_le_mul_of_nonneg_right hl ((by norm_num : (0:ℚ) ≤ 1).trans e.one)]
end Iris71.Geo.Echo
end
end

/- IrisEchoPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
open Module
variable {J : Ideal R} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
theorem Data.line (e : Data P F) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : P ⊔ image twist P ≤ J) (he : pEquation ∈ J)
    (hs : Nonconstant J 3) (hu : Nonconstant J 0)
    (hz : On g s J Γ) (pk : Packet72 g s t h) (ht : Tuning72 c h) (hΓ : Γ ⊆ t)
    (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ) :
    reciprocal (c.L₂ * degreeG P) * Γ.card ≤ (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * lineH J := by
  obtain ⟨⟨M,hm,h₀,b,h₁⟩,hn,hp⟩ := e.horizontal hj hd hl he
  obtain ⟨A,hA,hy,hx,ha⟩ := b.over hm h₀
  apply via_line hj hd hs
  intro E _ _ _ _ _ f hf
  apply via_line (show (projected true J).IsPrime from hj.comap _)
    (projected_line hj hd hs true) (projected_varies hs true)
  intro E' _ _ _ _ _ f' hf'
  have hr : Plane.Room θ (Plane.total A) A.natDegree (finrank (Generic 1) E')
      ((Plane.fee θ (planeX F) (planeY F)) / Plane.a θ) := by
    rw [hx,hy,←hf'.degree]
    exact e.room ((line_projection_le hj hd hs true).trans hn)
  obtain ⟨l,w,hL,hW,hfit⟩ := hr.span hA (hf'.plane_zero (h₁ b.mem) b.free ha)
    (by rw [hy];exact e.slope) (hf'.adjoin_pair he)
  have htop : lifted f' (max 1 l) w = ⊤ :=
    top_unique (hfit.ge.trans ((lift_plane f').trans (lifted_order (le_max_right _ _) le_rfl)))
  refine (mul_le_mul_of_nonneg_right (e.rate hw) (Nat.cast_nonneg _)).trans
    (hf.flat_price72 hd.le hu hz pk ht hΓ hp (le_max_left _ _) ?_ ?_ hf' htop)
  · rw [Nat.cast_max,Nat.cast_one]
    exact max_le e.allowed hL
  norm_num [θ] at hW ⊢
  linarith only [hW]
end Iris71.Geo.Echo
end
end

/- IrisEchoSpot -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
theorem from_width (f : Four) (a : Fin 4 →₀ ℕ) (ha : a ∈ f.support) :
    a 0+a 1+a 2 ≤ planeX (fourToFive f) := by
  have he : Finsupp.mapDomain Fin.castSucc a ∈ (fourToFive f).support := by
    rw [fourToFive,Last.incl,support_rename_of_injective (Fin.castSucc_injective 4)]
    exact Finset.mem_image.mpr ⟨a,ha,rfl⟩
  have hh := Finset.le_sup (f:=jetF slots) he
  change Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 0) +
    Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 1) +
    Finsupp.mapDomain Fin.castSucc a (Fin.castSucc 2) ≤ _ at hh
  simp only [Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective 4)] at hh
  exact hh
theorem anchor_zero (f : Four) (i : ℕ) (hw : degreeOf 2 (fourToFive f) = 0) :
    degreeOf 2 (fromJet ((Last.roll Ω 3 f).coeff i)) = 0 ∧
    planeX (fromJet ((Last.roll Ω 3 f).coeff i)) ≤ planeX (fourToFive f) := by
  have he : degreeOf (Fin.castSucc (2:Fin 4)) (fourToFive f) = degreeOf 2 f :=
    degreeOf_rename_of_injective (Fin.castSucc_injective 4) _
  have hn : degreeOf 2 f = 0 := he.symm.trans hw
  let g := (Last.roll Ω 3 f).coeff i
  constructor
  · change degreeOf (xSlot slots 2) (rename (xSlot slots) g) = 0
    rw [degreeOf_rename_of_injective jet_inj]
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mpr
    intro m hm
    obtain ⟨u,hu,h₀⟩ := Last.roll_support hm
    rw [h₀]
    exact degreeOf_le_iff.mp hn.le _ hu
  rw [jet_width,totalDegree]
  apply Finset.sup_le
  intro m hm
  obtain ⟨u,hu,h₀⟩ := Last.roll_support hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_three,h₀,h₀,h₀]
  exact from_width f _ hu
theorem anchor (e : Data P F) : ∃ f : JetRing, fromJet f ∉ P ∧
    fromJet f ∈ slab (planeX F) (planeX F) 0 0 ∧
    ∀ J : Ideal R, F ∈ J → Last.cyl (jetIdeal J) = Last.base J → f ∈ jetIdeal J := by
  obtain ⟨w,rfl⟩ := to_base e.second
  have hn : w ≠ 0 := fun h => e.law.prime.ne_zero (by rw [h,map_zero])
  have hh : Last.roll Ω 3 w ≠ 0 :=
    (map_ne_zero_iff _ (Last.roll Ω 3).injective).mpr hn
  let i := (Last.roll Ω 3 w).natDegree
  let f := (Last.roll Ω 3 w).coeff i
  have hf : f ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh
  have h₀ : fromJet f ≠ 0 := (map_ne_zero_iff _ (rename_injective _ jet_inj)).mpr hf
  obtain ⟨hu,hx⟩ := anchor_zero w i e.law.free
  refine ⟨f,?_,?_,?_⟩
  · intro h
    have ht := var_dvd 3 ((e.law.test _ hu).mp h) h₀
    rw [(fixed_jet f).1] at ht
    exact (not_le_of_gt e.first) ht
  · have hv : planeY (fromJet f) ≤ planeX (fromJet f) := by
      apply degreeOf_le_iff.mpr
      intro m hm
      exact (show m 1 ≤ m 0+m 1+m 2 by omega).trans (Finset.le_sup (f:=jetF slots) hm)
    exact slab_mem hx (hv.trans hx) hu (fixed_jet f).1.le (fixed_jet f).2.le
  intro J hj hJ
  have he : w ∈ Last.base J := hj
  rw [← hJ,Last.cylinder_mem] at he
  exact he i
end Iris71.Geo.Echo
end
end

/- IrisEchoAnchor -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
variable {J M : Ideal R}
def Stationary (J : Ideal R) := ∀ i : Fin 5, i ≤ 2 → ¬ Nonconstant J i
open Algebra in
theorem fixed_jets {J : Ideal JetRing} (hj : J.IsPrime) (hh : ∀ i, ¬ (∀ t : Ω, MvPolynomial.X i - C t ∉ J)) : dim J = 0 := by
  by_contra! hn
  have hd : 0 < dim J := Nat.pos_of_ne_zero hn
  choose c hc using fun i => not_forall_not.mp (hh i)
  let e := aeval (R:=Ω) c
  let q := Ideal.Quotient.mkₐ Ω J
  have he : (ofId Ω (JetRing ⧸ J)).comp e = q := by
    ext i : 1
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X]
    have hh : q (MvPolynomial.X i-MvPolynomial.C (c i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (hc i)
    rw [map_sub,sub_eq_zero] at hh
    exact hh.symm
  have he' (x : JetRing) : e x = 0 ↔ x ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change e x = 0 ↔ q x = 0
    rw [← he,AlgHom.comp_apply]
    exact (map_eq_zero_iff _ (ofId Ω (JetRing ⧸ J)).injective).symm
  let g := Ideal.Quotient.liftₐ J e (fun x hx => (he' x).mpr hx)
  have hi : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro y hy
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((he' _).mp hy)
  have ht := trdeg_le_of_injective g hi
  rw [quotient_dimension hj,show trdeg Ω Ω = 0 from trdeg_eq_zero] at ht
  exact (not_le.mpr hd) (by exact_mod_cast ht)
theorem fixed_cyl (hj : J.IsPrime) (hd : dim J = 1) (hg : pEquation ∈ J)
    (hs : Stationary J) :
    Last.cyl (jetIdeal J) = Last.base J ∧ dim (Last.base J) = 1 := by
  have h₁ : (Last.base J).IsPrime := hj.comap _
  have ht : dim J ≤ dim (Last.base J) := by
    by_contra! he
    exact cylinder_not_graph _ h₁ p7000 ((Last.cylinder_of_dim hj he).symm ▸ hg)
  have h₂ := dim_pullback fourToFive hj
  have he : dim (Last.base J) = 1 := (ht.antisymm h₂).symm.trans hd
  have hz : dim (jetIdeal J) = 0 := by
    apply fixed_jets (hj.comap fromJet)
    intro i hi
    apply hs (xSlot slots i) (by fin_cases i <;> decide)
    intro t ht
    apply hi t
    rw [Ideal.mem_comap,fromJet,map_sub,rename_X,rename_C]
    exact ht
  exact ⟨by rw [← twice];exact Last.cylinder_of_dim h₁ (by rw [twice,hz,he];decide),he⟩
theorem cyl_mono {K L : Ideal Four} (h : K ≤ L) : Last.cyl K ≤ Last.cyl L := by
  intro f hf
  rw [Last.cylinder_mem] at hf ⊢
  exact fun i => h (hf i)
theorem to_anchor (hp : Parent P false) (he : dim (Last.base P) = 2)
    (hj : J.IsPrime) (hl : P ≤ J) (hd : dim J = 1)
    (hg : pEquation ∈ J) (hs : Stationary J) (hv : Nonconstant J 3) :
    let M := Last.cyl (Last.base J)
    M.IsPrime ∧ P ≤ M ∧ M ≤ J ∧ dim M = 2 ∧ ¬ Nonconstant M 0 ∧
    1 ≤ mixed M [S,T] := by
  let M := Last.cyl (Last.base J)
  have h₁ : (Last.base J).IsPrime := hj.comap _
  have hm : M.IsPrime := Last.cylinder_prime h₁
  have hM : dim M = 2 := by rw [show M = _ from rfl,Last.cylinder_dim h₁,(fixed_cyl hj hd hg hs).2]
  have h₀ : M ≤ J := Last.cyl_le _
  refine ⟨hm,?_,h₀,hM,?_,?_⟩
  · have hh : Last.base P ≤ Last.base J := fun _ h => hl h
    exact (Last.cylinder_of_dim hp.prime (by rw [he,hp.size];decide)).ge.trans (cyl_mono hh)
  · obtain ⟨c,hc⟩ := not_forall_not.mp (hs 0 (by decide))
    intro hn
    apply hn c
    have hw : planeB (v 0-MvPolynomial.C c) = 0 := Nat.eq_zero_of_le_zero
      ((degreeOf_sub_le ..).trans (max_le (degreeOf_X_of_ne (by decide)).le (degreeOf_C ..).le))
    obtain ⟨u,hu⟩ := to_base hw
    rw [← hu] at hc ⊢
    change u ∈ Last.base M
    rw [show M = _ from rfl,Last.cyl_comap]
    exact hc
  have hx : Nonconstant M 3 := fun t h => hv t (h₀ h)
  obtain ⟨L,hL⟩ := proper_cut hm (show pEquation ∉ M from cylinder_not_graph _ h₁ p7000)
    (show dim M = 1+1 from hM)
  have hu := graph_mixed hL hM S_good
  rw [first_square hm hM hx,mul_zero,zero_add] at hu
  exact (lineN_pos hj hd hv).trans ((Geo.list_bound (f:=lineN) (hL.full J hj h₀ hg hd)
    (fun _ h => lineN_nn (hL.has _ h).2.2.2.le)).trans hu)
end Iris71.Geo.Echo
end
end

/- IrisEchoSpotCost -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
open Finset
open scoped Classical
variable {J M : Ideal R} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
def excluded (P : Ideal R) (g : Decoders) (s : K) (Γ : Finset K) :=
  Γ.filter (fun z => ∃ J : Ideal R, J.IsPrime ∧ dim J = 1 ∧ P ≤ J ∧ pEquation ∈ J ∧
    Nonconstant J 3 ∧ Stationary J ∧ atPrime g s J z)
def marked (g : Decoders) (s : K) (Γ : Finset K) (M : Ideal R) :=
  if ¬ Nonconstant M 0 ∧ 1 ≤ mixed M [S,T] then taken g s Γ M else ∅
theorem single_payment (hm : dim M = 2) (pk : Packet72 g s t h) (ht : Tuning72 c h) (hΓ : Γ ⊆ t) :
    (marked g s Γ M).card ≤ mixed M [S,T] := by
  rw [marked]
  split
  · rename_i h₀
    exact (constant_value72 (taken_on g s Γ M) h₀.1 pk ht ((taken_sub g s Γ M).trans hΓ)).trans h₀.2
  rw [card_empty,Nat.cast_zero]
  exact positive2 hm.le S_good T_good
theorem Data.excluded (e : Data P F) (pk : Packet72 g s t h) (ht : Tuning72 c h) (hΓ : Γ ⊆ t) :
    ((Echo.excluded P g s Γ).card:ℚ) ≤ (planeX F:ℚ)^2 := by
  obtain ⟨f,hf,hc,hu⟩ := anchor e
  obtain ⟨L,hL⟩ := proper_cut e.host.prime hf (show dim P = 2+1 from e.host.size)
  have hh := hL.globals [S,T] _ (repeat_pair S_good T_good) rfl (slab_good ..) hc
  rw [slab_mixed (repeat_pair S_good T_good) e.host.size.le le_rfl,e.law.total] at hh
  have hm : ((Echo.excluded P g s Γ).card:ℚ) ≤ (L.map (fun M => mixed M [S,T])).sum := by
    rw [←one_mul (((Echo.excluded P g s Γ).card:ℚ))]
    refine list_count (f:=marked g s Γ) ?_ zero_le_one ?_
    · intro z hz
      obtain ⟨hz,J,hj,hd,hl,hg,hs,hv,ha⟩ := mem_filter.mp hz
      obtain ⟨hp,hn,hr,he,h₀,h₁⟩ := to_anchor e.host e.base hj hl hd hg hv hs
      have hw : fromJet f ∈ Last.cyl (Last.base J) := by
        change f ∈ jetIdeal (Last.cyl (Last.base J))
        rw [←twice,Last.cyl_comap,twice]
        exact hu J (hl e.law.mem) (fixed_cyl hj hd hg hv).1
      refine ⟨_,hL.full _ hp hn hw he,?_⟩
      rw [marked,ite_eq_left ⟨h₀,h₁⟩]
      exact mem_filter.mpr ⟨hz,fun _ h => ha _ (hr h)⟩
    intro M hm
    rw [one_mul]
    exact single_payment (hL.has _ hm).2.2.2 pk ht hΓ
  norm_num at hh
  linarith only [hh,hm]
end Iris71.Geo.Echo
end
end

/- IrisEchoVertical -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
open Module Submodule
variable {J M : Ideal R} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
theorem vertical_jet (hj : J.IsPrime) (hd : dim J = 1) (hz : On g s J Γ)
    (h₀ : (Γ.card:ℚ) ≤ 1) (hn : ¬Stationary J) :
    (Γ.card:ℚ) ≤ 7*lineH J := by
  rcases Γ.eq_empty_or_nonempty with h|⟨z,hz'⟩
  · rw [h,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (by norm_num) (lineH_nn hd.le)
  unfold Stationary at hn
  push Not at hn
  obtain ⟨i,hi',hi⟩ := hn
  have hm : MvPolynomial.X i ∈ frame 1 2 := by
    fin_cases i
    · simpa only [pow_one,pow_zero,mul_one] using!
        (frame_mem (d:=1) (w:=2) (a:=1) (b:=0) (c:=0) (by decide) (by decide))
    · simpa only [pow_one,pow_zero,mul_one,one_mul] using!
        (frame_mem (d:=1) (w:=2) (a:=0) (b:=1) (c:=0) (by decide) (by decide))
    · simpa only [pow_one,pow_zero,mul_one,one_mul] using!
        (frame_mem (d:=1) (w:=2) (a:=0) (b:=0) (c:=1) (by decide) (by decide))
    · exact (by decide : ¬ (3:Fin 5) ≤ 2) hi' |>.elim
    · exact (by decide : ¬ (4:Fin 5) ≤ 2) hi' |>.elim
  apply le_trans _ (mixed_frame_line (d:=1) (w:=2) hd.le (D:=7) (by norm_num) (by norm_num))
  apply point_cut hj hd.le (frame_good ..) (hi (point g s z i)) _ (point_injective g s) hz
  · intro x hx'
    have he : x = z := Finset.card_le_one.mp (by exact_mod_cast h₀) x hx' z hz'
    simp [he]
  apply sub_mem hm
  rw [show MvPolynomial.C _ = algebraMap Ω R _ from rfl,Algebra.algebraMap_eq_smul_one]
  exact smul_mem _ _ (frame_good 1 2).1
theorem Data.curve (e : Data P F) (hj : J.IsPrime) (hd : dim J = 1)
    (hl : P ⊔ image twist P ≤ J) (he : pEquation ∈ J)
    (hz : On g s J Γ) (pk : Packet72 g s t h) (ht : Tuning72 c h) (hΓ : Γ ⊆ t)
    (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ)
    (h₀ : ∀ z ∈ Γ, ∀ J : Ideal R, J.IsPrime → dim J = 1 → P ≤ J → pEquation ∈ J →
      Nonconstant J 3 → atPrime g s J z → ¬Stationary J) :
    reciprocal (c.L₂ * degreeG P) * Γ.card ≤ (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * lineH J := by
  have hh (hx : (Γ.card:ℚ) ≤ 7*lineH J) :
      reciprocal (c.L₂ * degreeG P) * Γ.card ≤ (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * lineH J := by
    have hu := lineH_nn hd.le
    linarith only [hx,hu,mul_le_mul_of_nonneg_right e.allowed hu,
      mul_le_mul_of_nonneg_right (reciprocal_eighth (c.L₂*degreeG P)) (Nat.cast_nonneg (α:=ℚ) Γ.card)]
  by_cases hs : Nonconstant J 3
  · by_cases hu : Nonconstant J 0
    · exact e.line hj hd hl he hs hu hz pk ht hΓ hw
    apply hh
    rcases Γ.eq_empty_or_nonempty with h|⟨z,hz'⟩
    · rw [h,Finset.card_empty,Nat.cast_zero]
      exact mul_nonneg (by norm_num) (lineH_nn hd.le)
    exact vertical_jet hj hd hz (constant_value72 hz hu pk ht hΓ)
      (h₀ z hz' J hj hd (sup_le_iff.mp hl).1 he hs (hz z hz'))
  exact hh (vertical hj hd he hs hz)
end Iris71.Geo.Echo
end
end

/- IrisEchoSurface -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
open Module Submodule
variable {J M : Ideal R} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
theorem Data.surface (e : Data P F) (hm : M.IsPrime) (hd : dim M = 2)
    (hl : P ⊔ image twist P ≤ M)
    (hz : On g s M Γ) (pk : Packet72 g s t h) (ht : Tuning72 c h) (hΓ : Γ ⊆ t)
    (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ)
    (h₀ : ∀ z ∈ Γ, ∀ J : Ideal R, J.IsPrime → dim J = 1 → P ≤ J → pEquation ∈ J →
      Nonconstant J 3 → atPrime g s J z → ¬Stationary J) :
    reciprocal (c.L₂ * degreeG P) * Γ.card ≤
      (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * (Census.p * surfaceH M + surfaceJ M) := by
  have hp := e.proper hm hl hd
  obtain ⟨L,hL⟩ := proper_cut hm hp (show dim M = 1+1 from hd)
  have he (l : List (Ideal R)) :
      (l.map (fun J => (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * lineH J)).sum =
        (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * ((l.map (fun J => mixed J [«Y»])).sum/88024) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons,List.sum_cons,ih]
      unfold lineH
      ring
  apply le_trans (div_sum hL hm hd hp hz (fun z _ => pEquation_zero g s z)
    (reciprocal_nn _) (price:=fun J => (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * lineH J) ?_)
  · rw [he]
    apply mul_le_mul_of_nonneg_left _ (le_trans zero_le_one e.allowed)
    unfold surfaceH surfaceJ
    rw [←p_eq,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (graph_mixed hL hd jet_good) (by norm_num)
  intro J hj Γ' hsub h'
  obtain ⟨hJ,hj₁,hj₂,hj₃⟩ := hL.has J hj
  exact e.curve hJ hj₃ (hl.trans hj₁) hj₂ h' pk ht (hsub.trans hΓ) hw
    (fun z hz => h₀ z (hsub hz))
end Iris71.Geo.Echo
end
end

/- IrisEchoCross -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
open Module Submodule
variable {J M : Ideal R} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
theorem cross_aux (hj : J.IsPrime) (hd : dim J = 1)
    (m : ℕ) (hu : v 3 ^ m - v 4 ∉ J) (hz : On g s J Γ)
    (he : ∀ z ∈ Γ, aeval (R:=Ω) (point g s z) (v 3 ^ m - v 4) = 0) :
    (Γ.card:ℚ) ≤ m*lineN J+lineR J := by
  have hh := point_cut hj hd.le ((S_good.pow m).mul T_good) hu (graph_member m)
    (point_injective g s) hz he
  have hl : ProperList (K:=Ω) (L:=R) [] := by simp [ProperList]
  rw [mixed_mul hl hd.le (S_good.pow m) T_good,mixed_pow hl hd.le S_good] at hh
  exact hh
theorem opposite_nn (hd : dim J = 1) : 0 ≤ lineR J :=
  mixed_nonneg (proper1 T_good) hd.le
theorem cross (hj : J.IsPrime) (hd : dim J = 1) (h₀ : lineR J < Census.p)
    (hz : On g s J Γ) :
    (Γ.card:ℚ) ≤ Census.p*lineN J+lineR J + 7*lineH J := by
  have hn := lineN_nn hd.le
  have hr := opposite_nn hd
  have hh := lineH_nn hd.le
  by_cases he : pEquation ∈ J
  · have hs : ¬Nonconstant J 3 := by
      intro hs
      have h := (graph_cost hj hd hs he).1
      rw [h] at h₀
      linarith only [h₀,mul_le_mul_of_nonneg_left (lineN_pos hj hd hs)
        (show 0 ≤ Census.p by norm_num [Census.p])]
    exact (vertical hj hd he hs hz).trans (le_add_of_nonneg_left
      (add_nonneg (mul_nonneg (by norm_num [Census.p]) hn) hr))
  have h := cross_aux hj hd p7000 he hz (fun z _ => pEquation_zero g s z)
  rw [p_eq] at h
  exact h.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hh))
end Iris71.Geo.Echo
end
end

/- IrisEchoTally -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
open Module Submodule
variable {J M : Ideal R} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
open Finset
theorem cross_total {C : Finset (Ideal R)}
    (has : ∀ J ∈ C, J.IsPrime ∧ P ≤ J ∧ image twist P ≤ J ∧ dim J = 1)
    (hN : (∑ J ∈ C, lineN J) ≤ degreeG P * degreeJ P / Link.c θ)
    (hR : (∑ J ∈ C, lineR J) ≤ degreeG P * degreeJ P / Link.c θ)
    (hY : (∑ J ∈ C, mixed J [«Y»]) ≤ 88024*degreeJ P*degreeJ P / Link.c θ)
    (hg : degreeG P ≤ 668) (hj : degreeG P * degreeJ P ≤ 668*(142*(1460-668/2))) (hr : 0 ≤ degreeJ P)
    (g : Decoders) (s : K) (Γ : Finset K) :
    (∑ J ∈ C, ((taken g s Γ J).card:ℚ)) ≤
      (Census.p+1)*degreeG P * degreeJ P / Link.c θ + 7*degreeJ P^2 / Link.c θ := by
  have h₀ : degreeG P * degreeJ P / Link.c θ < Census.p := by
    have hu := hj
    norm_num [Link.c,θ,Census.p]
    linarith only [hu]
  have h (J : Ideal R) (h : J ∈ C) : ((taken g s Γ J).card:ℚ) ≤
      Census.p*lineN J+lineR J + 7*lineH J := by
    obtain ⟨hp,_,_,hd⟩ := has J h
    exact cross hp hd ((single_le_sum (f:=lineR)
      (fun j h' => opposite_nn (has j h').2.2.2) h).trans_lt (hR.trans_lt h₀))
      (taken_on g s Γ J)
  apply (sum_le_sum h).trans
  simp only [sum_add_distrib,←mul_sum,lineH,←sum_div]
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hN
    (show 0 ≤ Census.p by norm_num [Census.p])) hR)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hY
      (show (0:ℚ) ≤ 88024 by norm_num)) (show (0:ℚ) ≤ 7 by norm_num))).trans
  exact le_of_eq (by ring)
theorem Data.sheet_total {U : Finset (Ideal R)} (e : Data P F)
    (b : Ledger P (image twist P) a U)
    (pk : Packet72 g s t h) (ht : Tuning72 c h) (hΓ : Γ ⊆ t)
    (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ)
    (h₀ : ∀ z ∈ Γ, ∀ J : Ideal R, J.IsPrime → dim J = 1 → P ≤ J → pEquation ∈ J →
      Nonconstant J 3 → atPrime g s J z → ¬Stationary J) :
    reciprocal (c.L₂ * degreeG P) * (∑ M ∈ U, ((taken g s Γ M).card:ℚ)) ≤
      (Census.p+1)*degreeG P*(Plane.fee θ (planeX F) (planeY F))*a / Plane.a θ := by
  rw [mul_sum]
  have h (M : Ideal R) (hm : M ∈ U) :
      reciprocal (c.L₂ * degreeG P) * (taken g s Γ M).card ≤
        (Plane.fee θ (planeX F) (planeY F)) / Plane.a θ * (Census.p * surfaceH M + surfaceJ M) := by
    obtain ⟨hM,h₁,h₂⟩ := b.has M hm
    exact e.surface hM h₂ h₁ (taken_on g s Γ M) pk ht ((taken_sub ..).trans hΓ) hw
      (fun z hz => h₀ z (taken_sub _ _ _ _ hz))
  apply (sum_le_sum h).trans
  rw [←mul_sum,sum_add_distrib,←mul_sum]
  have h' := add_le_add (mul_le_mul_of_nonneg_left b.left
    (show 0 ≤ Census.p by norm_num [Census.p])) b.right
  apply (mul_le_mul_of_nonneg_left h' (zero_le_one.trans e.allowed)).trans
  exact le_of_eq (by ring)
end Iris71.Geo.Echo
end
end

/- IrisEchoIncidence -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Echo
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual Flow Ruling
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open K1_14 (L liftPoly)
open MvPolynomial
variable {P : Ideal R} {F : R} {H : Raw} {x y a d : ℕ}
local notation "v" => MvPolynomial.X
open Module Submodule
variable {J M : Ideal R} {g : Decoders} {s : K} {Γ t : Finset K} {h : ℕ} {c : Phase}
open Finset
open scoped Classical
theorem Data.incidence (e : Data P F) (hi : degreeI P = 0)
    {f : JetRing} {b : ℕ} (j : JetLaw P f b a)
    (hg : degreeG P ≤ 668) (hj : degreeG P * degreeJ P ≤ 668*(142*(1460-668/2))) (hr : 0 ≤ degreeJ P)
    (hz : On g s P Γ) (pk : Packet72 g s t h) (ht : Tuning72 c h) (hΓ : Γ ⊆ t)
    (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ)
    (h₀ : ∀ z ∈ Γ, ∀ J : Ideal R, J.IsPrime → dim J = 1 → P ≤ J → pEquation ∈ J →
      Nonconstant J 3 → atPrime g s J z → ¬Stationary J) :
    reciprocal (c.L₂ * degreeG P) * ((Γ.card:ℚ) -
      ((Census.p+1)*degreeG P * degreeJ P / Link.c θ + 7*degreeJ P^2 / Link.c θ)) ≤
      (Census.p+1)*degreeG P*(Plane.fee θ (planeX F) (planeY F))*a / Plane.a θ := by
  have hp := e.host
  obtain ⟨U,hU⟩ := ledger hp e.base hi j
  have hq := parent hp
  obtain ⟨C,hC,covers,hN,hR,hY⟩ := Pairing.incidence hp hq hi ((degree_j hp.size).trans hi)
  rw [degree_i hp.size] at hN hY
  rw [degree_g hp.size] at hR
  have hd := cross_total hC hN hR hY hg hj hr g s Γ
  apply le_trans _ (e.sheet_total hU pk ht hΓ hw h₀)
  apply mul_le_mul_of_nonneg_left _ (reciprocal_nn _)
  have hs := samples hp e.base pk ht hΓ hz
  have hu : Γ ⊆ C.biUnion (taken g s Γ) ∪ U.biUnion (taken g s Γ) := by
    intro z hzg
    rcases covers (point g s z) (mem_zeroLocus_iff.mpr (hz z hzg))
      (mem_zeroLocus_iff.mpr (hs z hzg)) with ⟨J,hj,hj'⟩|⟨M,h₁,h₂,h₃,h₄,h₅⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨J,hj,mem_filter.mpr
        ⟨hzg,mem_zeroLocus_iff.mp hj'⟩⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨M,hU.all M ⟨h₁,sup_le h₂ h₃,h₄⟩,
      mem_filter.mpr ⟨hzg,mem_zeroLocus_iff.mp h₅⟩⟩)
  have hcard : (Γ.card:ℚ) ≤ (∑ J ∈ C, ((taken g s Γ J).card:ℚ)) +
      (∑ M ∈ U, ((taken g s Γ M).card:ℚ)) := by
    exact_mod_cast (card_le_card hu).trans
      ((card_union_le _ _).trans (Nat.add_le_add card_biUnion_le card_biUnion_le))
  linarith only [hd,hcard]
theorem Data.charge (e : Data P F) (hi : degreeI P = 0)
    {f : JetRing} {b : ℕ} (j : JetLaw P f b a)
    (hg : degreeG P ≤ 668) (hj : degreeG P * degreeJ P ≤ 668*(142*(1460-668/2))) (hr : 0 ≤ degreeJ P)
    (hz : On g s P Γ) (pk : Packet72 g s t h) (ht : Tuning72 c h) (hΓ : Γ ⊆ t)
    (hw : (c.L:ℚ) ≤ c.L₂*Plane.a θ) :
    reciprocal (c.L₂ * degreeG P) * ((Γ.card:ℚ) - (planeX F:ℚ)^2 -
      ((Census.p+1)*degreeG P * degreeJ P / Link.c θ + 7*degreeJ P^2 / Link.c θ)) ≤
      (Census.p+1)*degreeG P*(Plane.fee θ (planeX F) (planeY F))*a / Plane.a θ := by
  let Λ := Echo.excluded P g s Γ
  have hs : Γ \ Λ ⊆ Γ := sdiff_subset
  apply le_trans _ (e.incidence hi j hg hj hr (fun z hx => hz z (hs hx)) pk ht (hs.trans hΓ) hw ?_)
  · apply mul_le_mul_of_nonneg_left _ (reciprocal_nn _)
    refine sub_le_sub ?_ le_rfl
    have hh : (Γ.card:ℚ) ≤ ((Γ \ Λ).card:ℚ)+Λ.card := by
      exact_mod_cast (card_le_card (show Γ ⊆ (Γ \ Λ) ∪ Λ by
        intro z hz; by_cases hu : z ∈ Λ <;> simp [hu,hz])).trans (card_union_le _ _)
    exact sub_le_iff_le_add.mpr (hh.trans (add_le_add_right (e.excluded pk ht hΓ) _))
  intro z hz J hj hd hl he hn hu hst
  exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hs hz,J,hj,hd,hl,he,hn,hst,hu⟩)
end Iris71.Geo.Echo
end
end

section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable (q : Live72 g w t Γ h P r)
include q

theorem headroom (axis : isAxis P = false) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hb : 1 ≤ planeB F) :
    0 < degreeI P ∧ degreeI P ≤ 19000 ∧ degreeJ P ≤ 300000 ∧
    (planeX F:ℚ)*degreeJ P ≤ 570000000 ∧
    r.N*Settlement.scale + (Flow.curveLoss r.G+(degreeI P/Link.c θ)^2) ≤ Γ.card := by
  have hd := q.degrees
  have hg := q.ordinary axis
  have hi : 0 < degreeI P := by
    have h₁ : 0 < (2*θ-θ^2) := by norm_num [θ]
    have h₂ : (0:ℚ) < d := by exact_mod_cast p.pos
    have h₃ : (0:ℚ) < planeB F := by exact_mod_cast hb
    exact (mul_pos h₁ (mul_pos h₂ h₃)).trans_le (p.lowerI q.parent.prime q.parent.size hv)
  have hu := q.first
  have hj := q.second
  norm_num [Lines.A,Lines.B] at hu hj
  have hm : degreeI P ≤ 13*r.H := by linarith only [hu,hd.1,hd.2.2.1]
  have hh : degreeI P ≤ 19000 := by linarith only [hm,q.left]
  refine ⟨hi,hh,by linarith only [hj,hd.1,q.right],?_,?_⟩
  · have hx := (depth_width q.parent.size p).trans (depth_global p q.parent.size q.base)
    have hs : 0 ≤ degreeJ P := by rw [hg.2.2]; exact (mul_nonneg (by norm_num [Lines.A]) (sub_nonneg.mpr q.back))
    have hx' : 0 ≤ r.G/θ := div_nonneg hd.1 Dual.slope.pos.le
    have hv' : degreeJ P ≤ 4*Lines.A*(1460-r.G/2) :=
      q.second.trans (mul_le_mul_of_nonneg_left (sub_le_sub q.right le_rfl) (by norm_num [Lines.A]))
    apply (mul_le_mul hx hv' hs hx').trans
    norm_num [θ,Lines.A]
    linarith only [sq_nonneg (r.G-1460)]
  apply le_trans _ q.reserve
  have hs := mul_le_mul hh hm hi.le (show (0:ℚ) ≤ 19000 by decide)
  have he := mul_le_mul hd.2.1 (show r.G ≤ 2*r.H by linarith only [q.front]) hd.1
    (show (0:ℚ) ≤ 2920 by decide)
  norm_num [Flow.curveLoss,Link.c,θ]
  linarith only [hs,he,hd.2.2.1,hd.2.2.2]

variable {b : Tariff}

theorem trial (axis : isAxis P = false) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hb : 1 ≤ planeB F) (hn : ParentProbe P F) (cfg : Numbers72 b) (ht : Tuning72 b.phase h) :
    ∃ Γ', Trial72 b.phase (mapped72 r) P F d Γ' := by
  have hx : 1 ≤ planeX F := by have h₁ := p.xy;have h₂ := q.banShort hv p;omega
  have hp : Parent P false := by simpa only [axis] using q.parent
  obtain ⟨hi,hu,hj,hw,he⟩ := q.headroom axis hv p hb
  obtain ⟨f,a,l,hf⟩ := jet_law hp
  have data : Packet72 g w t h := q.data
  obtain ⟨Γ',hs,hr,hc⟩ := clear_samples72 hp hf (last_positive hf p hb) hi hu data ht q.subset
  have hJ := q.ordinary axis
  have h₁ := hJ.2.1.trans (left72 r).symm
  have h₂ := hJ.2.2.trans (right72 r).symm
  have ha : planeA F < p7000 := by
    have hd := (q.planar hv p).2.1
    exact_mod_cast (show (planeA F:ℚ) < p7000 by
      apply lt_of_le_of_lt _ (show (450000:ℚ) < p7000 by norm_num [p7000]); linarith only [hd,q.right,q.degrees.1])
  refine ⟨Γ',hp,hv,p,hx,hb,hJ.1,h₁,h₂,h₂.ge.trans hj,.inr ?_,?_⟩
  · change r.N*Settlement.scale + Flow.curveLoss r.G ≤ Γ'.card
    linarith only [he,hc]
  intro k u l fare
  exact graph_paid72 p hp hv hx ha hb hJ.1 (q.degrees.2.1.trans (by norm_num)) hj hw hn
    data ht cfg.balance (hs.trans q.subset) (fun _ hm => q.cover _ (hs hm)) hr fare

end Iris71.Certificate.Corridor.Section.Live72
end
end
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable {b : QuotePanel}

def Outlet72 (b : QuotePanel) (P : Ideal R) (r : Entry) :=
  ∃ v : Family, Admissible72 v P ∧ (v = .back → Iris71.Geo.Classified .back P) ∧
    ParentCase b (WithGrade r v) P

variable (q : Live72 g w t Γ h P r)
include q

theorem minorRoute (axis : isAxis P = false) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hb : 1 ≤ planeB F) (hn : ParentProbe P F) (cfg : Numbers72 b.sheet.law)
    (ht : Tuning72 b.sheet.law.phase h) (hy : planeY F = 1) (hx : planeX F ≤ 5) :
    Outlet72 b P r := by
  obtain ⟨_,c⟩ := q.trial axis hv p hb hn cfg ht
  have h₀ := (mul_nonneg (Dual.val_nn _) q.degrees.2.2.1).trans q.high.le
  have hg := (q.cuts hv p).2.2.2.2.2.2
  have hx' : 1 ≤ planeX F := hy.ge.trans p.xy
  have step (k : ℕ) (hk : 9 ≤ k) (hl : k ≤ 11) (hg' : Admissible72 (face k) P)
      (hu : ∀ x ≥ r.G, r.G/2 + b.sheet.law.tax.lowRate k x*r.N ≤ r.H)
      (cheap : k = 9 → r.N ≤ Dual.val 417619641) : Outlet72 b P r := by
    refine ⟨face k,hg',?_,ParentCase.curve (k:=k) ⟨axis,hv,hk,by omega,rfl,hg,fun _ => hu,cheap,
      fun h => by omega,fun h => by omega,fun h => by omega,
      fun _ => ⟨F,d,p,hn,hy,by omega⟩,fun h => by omega,fun h => by omega⟩⟩
    unfold face;split_ifs <;> simp
  by_cases he : 5 ≤ planeX F
  · exact step 10 (by decide) (by decide) (show Admissible72 .weak P from
      ⟨F,d,p,hy.ge,he,hb⟩)
      (fun _ hl => cfg.low_bound_5 h₀ q.front (c.cut_5 hx hy) hl) (fun h => by omega)
  by_cases hf : (1 ≤ planeX F ∧ 18 ≤ planeB F) ∨ (2 ≤ planeX F ∧ 14 ≤ planeB F) ∨
      (3 ≤ planeX F ∧ 10 ≤ planeB F) ∨ (4 ≤ planeX F ∧ 6 ≤ planeB F)
  · exact step 11 (by decide) (by decide) (show Admissible72 .front P from p.front hy.ge hf)
      (fun _ hl => cfg.low_bound_4 h₀ q.front (c.cut_4 (by omega) hy) hl)
      (fun h => by omega)
  exact step 9 (by decide) (by decide) (show Admissible72 .base P from trivial)
    (fun _ hl => cfg.low_bound_4 h₀ q.front (c.cut_4 (by omega) hy) hl)
    (fun _ => q.lowCount hv p (by omega) hy hb (by omega) (by omega))

theorem generalRoute (axis : isAxis P = false) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hb : 1 ≤ planeB F) (hn : ParentProbe P F) (cfg : Numbers72 b.sheet.law)
    (ht : Tuning72 b.sheet.law.phase h) : Outlet72 b P r := by
  by_cases hl : planeY F = 1 ∧ planeX F ≤ 5
  · exact q.minorRoute axis hv p hb hn cfg ht hl.1 hl.2
  have hx := q.banShort hv p
  obtain ⟨_,c⟩ := q.trial axis hv p hb hn cfg ht
  have h₀ := (mul_nonneg (Dual.val_nn _) q.degrees.2.2.1).trans q.high.le
  have hu (x : ℚ) (hl : r.G ≤ x) := cfg.high_bound h₀ q.degrees.1 q.front (c.proper (by omega)) hl
  have hg := (q.cuts hv p).2.2.2.2.2.2
  refine ⟨.full,p.full (by omega),by simp,ParentCase.curve (k:=12)
    ⟨axis,hv,by decide,by decide,rfl,hg,fun h => by omega,fun h => by omega,
      fun _ => hu,fun h => by omega,fun h => by omega,fun h => by omega,?_,fun h => by omega⟩⟩
  intro _
  refine ⟨F,d,p,?_⟩
  by_cases h : planeY F = 0
  · have hh : (137:ℚ) ≤ planeX F := by exact_mod_cast hx h
    exact Or.inl ⟨h,by change 1 ≤ r.G; linarith only [hh,(q.cuts hv p).1]⟩
  exact Or.inr ⟨hn,by omega,by omega⟩
end Iris71.Certificate.Corridor.Section.Live72
end
end
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable (q : Live72 g w t Γ h P r)
include q

open Echo MvPolynomial

theorem narrowDormant (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (ha : 1 ≤ planeA F) (hb : planeB F = 0) (hy : planeY F = 1)
    (hx : planeX F ≤ 5) (hg : 900 ≤ r.G) : False := by
  have hw : degreeOf 2 (twist F) = 0 := (twist_deg F 2).trans p.free
  have hu : planeY (twist F) = 1 := (twist_deg F 1).trans hy
  have ht : planeA (twist F) = 0 := (twist_deg F 4).trans hb
  have hs : planeB (twist F) = planeA F := twist_deg F 3
  have hn : ¬ F ∣ twist F := by
    intro e
    have hh := var_dvd 3 e ((map_ne_zero_iff _ twist.injective).mpr p.prime.ne_zero)
    exact (not_le_of_gt ha) ((show planeA F ≤ planeA (twist F) from hh).trans_eq ht)
  let R₀ := Slope.det F (twist F)
  have hA : planeA R₀ ≤ planeA F := (Slope.det_degree 3).trans (by change planeA F + planeA (twist F) ≤ _; rw [ht,add_zero])
  have hB : planeB R₀ ≤ planeA F := (Slope.det_degree 4).trans (by change planeB F + planeB (twist F) ≤ _; rw [hb,hs,zero_add])
  have hW : degreeOf 2 R₀ = 0 :=
    Nat.eq_zero_of_le_zero ((Slope.det_degree 2).trans (by rw [p.free,hw]))
  have hY := Slope.det_free hy.le hu.le
  have hX := Slope.det_width hx ((twist_width F).le.trans hx)
  have hz (z) (hz : z ∈ Γ) : aeval (point g w z) R₀ = 0 := by
    have hF := q.cover z hz F p.mem
    dsimp only [R₀]
    rw [Slope.det,map_sub,map_mul,map_mul,evaluated q.data q.span (q.subset hz) F hb,
      hF,map_zero,mul_zero,zero_mul,sub_self]
  have hm := (q.cuts hv p).2.1
  have hp : planeA F < p7000 := by
    exact_mod_cast (show (planeA F:ℚ) ≤ 450000 by linarith only [hm,q.right,hg]).trans_lt
      (show (450000:ℚ) < p7000 by norm_num [p7000])
  have hd := q.shortValue (D:=9) hz (Slope.det_ne p.prime hy hn) hW hY (hA.trans_lt hp)
    hX (by decide) (by decide)
  have hq := Nat.cast_le (α:=ℚ) |>.mpr hd
  norm_num [p7000] at hq
  have hr := q.count
  have hj := q.wide
  unfold Settlement.scale at hr
  norm_num [Dual.val,Dual.unit,rat] at hj
  linarith only [hq,hr,hj,hm,hg,q.right,Nat.cast_le (α:=ℚ) |>.mpr hA,
    Nat.cast_le (α:=ℚ) |>.mpr hB]

theorem reverseTrial (axis : isAxis P = false) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (ha : 1 ≤ planeA F) (hb : planeB F = 0) (hy : 1 ≤ planeY F)
    (hn : ParentProbe P F) {b : Tariff} (cfg : Numbers72 b) (ht : Tuning72 b.phase h)
    (hg : r.G ≤ 900) :
    ∃ Γ', DrowsyTrial b.phase (mapped72 r) P F d Γ' := by
  have hp : Parent P false := by simpa only [axis] using q.parent
  have hJ := q.ordinary axis
  have hj := hJ.2.2.trans (right72 r).symm
  have hi : degreeI P = 0 := by
    have h₀ := p.linked_ratio hp
    rw [hb,Nat.cast_zero,zero_mul] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  have hv' : 0 < degreeJ P := (mul_pos (show 0 < 2*θ-θ^2 by norm_num [θ])
    (mul_pos (show (0:ℚ) < d by exact_mod_cast p.pos)
      (show (0:ℚ) < planeA F by exact_mod_cast ha))).trans_le (p.lowerJ hp.prime hp.size hv)
  have hu := q.second
  norm_num [Lines.A] at hu
  have hm : degreeJ P ≤ 142*r.J := by linarith only [hu,q.degrees.1,q.degrees.2.2.2]
  have h₁ : degreeJ P ≤ 207320 := by linarith only [hm,q.right]
  have h₂ : (planeX F:ℚ)*degreeJ P ≤ 570000000 := by
    have hx := (depth_width hp.size p).trans (depth_global p hp.size (q.base.trans hg))
    have hv₀ : (planeX F:ℚ) ≤ 2742 := hx.trans (by norm_num [θ])
    exact (mul_le_mul hv₀ h₁ hv'.le (by norm_num)).trans (by norm_num)
  have hd : planeA F < p7000 := by
    exact_mod_cast (show (planeA F:ℚ) ≤ 450000 by
      linarith only [(q.cuts hv p).2.1,q.right,q.degrees.1]).trans_lt
      (show (450000:ℚ) < p7000 by norm_num [p7000])
  obtain ⟨f,a,l,hf⟩ := jet_law hp
  have data : Packet72 g w t h := q.data
  obtain ⟨Γ',hs,hr,hc⟩ := clear_second hp hf (last_second hf p ha) hv'
    (h₁.trans (by norm_num)) data ht q.subset
  refine ⟨Γ',hp,hv,p,hy.trans p.xy,hb,hJ.1,hi,hj,hj.ge.trans (h₁.trans (by norm_num)),.inr ?_,?_⟩
  · change r.N*Settlement.scale + Flow.curveLoss r.G ≤ Γ'.card
    have hs' := mul_le_mul h₁ hm hv'.le (show (0:ℚ) ≤ 207320 by decide)
    have he := mul_le_mul hg (show r.G ≤ 2*r.H by linarith only [q.front]) q.degrees.1
      (show (0:ℚ) ≤ 900 by decide)
    norm_num [Flow.curveLoss,Link.c,θ] at hc ⊢
    linarith only [q.reserve,hc,he,hs',q.degrees.2.2.1,q.degrees.2.2.2]
  intro k u l fare
  exact drowsy_paid p hp hv (hy.trans p.xy) hd ha hJ.1 (hg.trans (by norm_num))
    (h₁.trans (by norm_num)) h₂ hn data ht cfg.balance (hs.trans q.subset)
    (fun _ hm => q.cover _ (hs hm)) hr fare
end Iris71.Certificate.Corridor.Section.Live72
end
end
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable (q : Live72 g w t Γ h P r)
include q


theorem reverseSmall (axis : isAxis P = false) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (ha : 1 ≤ planeA F) (hb : planeB F = 0) (hy : 1 ≤ planeY F)
    (hn : ParentProbe P F) {b : Tariff} (cfg : Numbers72 b) (ht : Tuning72 b.phase h)
    (hg : r.G ≤ 900) : False := by
  obtain ⟨Γ',u⟩ := q.reverseTrial axis hv p ha hb hy hn cfg ht hg
  have hm := depth_width q.parent.size p
  have hh := depth_height p
  have he := (graph_fee q.parent.size).trans (q.ordinary axis).1
  have hi := graph_index q.parent.size
  have hv₀ : 1 ≤ depthN P := le_trans (by exact_mod_cast hy) hh
  obtain ⟨M,hM⟩ := depth_nat q.parent.size
  obtain ⟨N,hN⟩ := depth_nat' p
  have hu := u.bill (.high hv₀ M N hM hN) (Link.high_pos Dual.slope _).le
    (high_direct hi hm hh (depth_order q.parent.size) hv₀ he.le)
  rw [right72] at hu
  have hk : (1:ℚ)/500 ≤ reciprocal (b.phase.L₂*r.G) := by
    apply le_trans _ (reciprocal_anti (mul_le_mul
      (show (b.phase.L₂:ℚ) ≤ 276686 by exact_mod_cast cfg.limit) hg q.degrees.1 (by norm_num)))
    norm_num [reciprocal,max_def,min_def]
  have hn₀ := (mul_nonneg (Dual.val_nn _) q.degrees.2.2.1).trans q.high.le
  have hn₁ := mul_nonneg (show 0 ≤ 4*Lines.A by norm_num [Lines.A]) (sub_nonneg.mpr q.back)
  have hu' := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hn₀)
    Census.scale_pos.le).trans (hu.trans (mul_le_mul_of_nonneg_left
      (high_cost q.degrees.1 hg) hn₁))
  have hw := q.wide
  norm_num [Census.scale,areaCost,max_def,Dual.val,unit,rat,Lines.A] at hu' hw
  linarith only [q.degrees.1,q.degrees.2.2.2,hu',hw]
end Iris71.Certificate.Corridor.Section.Live72
end
end
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable {b : QuotePanel} {H : Raw}

structure Lids72 (d₂ : ℕ) (r : Entry) (P : Ideal R) : Prop where
  full : Iris71.Geo.Classified .full P → r.G ≤ 668 ∧ r.H ≤ 640 ∧ r.J ≤ 640
  front : Iris71.Geo.Classified .front P → r.H ≤ 640
  back : Iris71.Geo.Classified .back P → r.J ≤ 640
  highG : d₂ = 150000 → Iris71.Geo.Classified .full P → r.G ≤ 100

theorem graphPay {c : Tariff} (cfg : Numbers72 c) (hg : 0 < r.G) (hh : r.G/2 ≤ r.H)
    (h : r.N * Settlement.scale ≤ graphFee72 c.tax.g₁ r.G (4*Lines.B*(r.H-r.G/2))) :
    ∀ x ≥ r.G, ∀ z ≥ r.H-r.G/2, r.G/2 + 1/c.tax.graphCost x z*r.N ≤ r.H := by
  intro x hx z hz
  have ht : 0 < c.tax.g₁ := by rcases cfg.tier with ⟨_,e⟩|e <;> omega
  have h₁ := hg.trans_le hx
  have h₂ := sub_nonneg.mpr hh
  have h₃ := h₂.trans hz
  have h₄ : 0 < c.tax.graphCost x z := by
    unfold Tax.graphCost
    have : 0 < Dual.val c.tax.g₁ := Dual.val_pos ht
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos this (pow_pos h₁ _))
      (mul_nonneg (Dual.val_nn _) (sq_nonneg _))) (mul_nonneg (Dual.val_nn _) (mul_nonneg h₁.le h₃))
  have h₅ : c.tax.graphCost r.G (r.H-r.G/2) ≤ c.tax.graphCost x z := by
    unfold Tax.graphCost
    exact add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le hx 2) (Dual.val_nn _))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂ hz 2) (Dual.val_nn _)))
      (mul_le_mul_of_nonneg_left (mul_le_mul hx hz h₂ h₁.le) (Dual.val_nn _))
  rw [add_comm,←le_sub_iff_add_le,div_mul_eq_mul_div,one_mul,div_le_iff₀ h₄]
  apply le_trans _ (mul_le_mul_of_nonneg_left h₅ h₂)
  rw [Tax.graphCost,cfg.second,cfg.third]
  norm_num [graphFee72,Lines.B,Dual.val,Dual.unit,rat,Settlement.scale] at h ⊢
  linarith only [h]

variable (q : Live72 g w t Γ h P r)
include q

theorem narrowGraph (axis : isAxis P = false) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hb : 1 ≤ planeB F) (v : InGraph P F H) (lid : Lids72 b.sheet.law.tax.d₂ r P) (hy : planeY F = 1)
    (hx : planeX F ≤ 5) : False := by
  have hp : Parent P false := by simpa only [axis] using q.parent
  have hu : (planeB F:ℚ) ≤ 15907 := by
    by_cases hh : 18 ≤ planeB F
    · have hl := lid.front (p.front hy.ge (.inl ⟨hy.ge.trans p.xy,hh⟩))
      have hc := (plane_base hp hv p).trans q.first
      norm_num [Plane.a,θ,Lines.B] at hc
      linarith only [hc,hl,q.degrees.1]
    exact_mod_cast (show planeB F ≤ 15907 by omega)
  have hx' : (planeX F:ℚ) ≤ 5 := by exact_mod_cast hx
  have hl : 2*planeX F*(planeB F:ℚ) < p7000 := by
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hx' (by norm_num)) hu
      (Nat.cast_nonneg _) (by norm_num)).trans_lt (by norm_num [p7000])
  have hh := Pin.slice_price72 hp hv p v hy.ge hb hl q.data q.span q.subset q.cover
  have hm := Pin.pin_cap72 hp hv p v hy hx hu
  have hi := q.first
  have h₀ := q.high
  have hc := q.reserve
  norm_num [Dual.val,Dual.unit,rat] at h₀
  norm_num [Lines.B] at hi
  unfold Settlement.scale at hc
  linarith only [q.degrees.2.2.1,q.degrees.2.2.2,(p.one_le hp.size hy.ge).trans q.base,
    h₀,hi,hm,hc,hh,pow_le_pow_left₀ (Nat.cast_nonneg _) hx' 2]

theorem graphRoute (axis : isAxis P = false) (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d)
    (hb : 1 ≤ planeB F) (v : InGraph P F H) (lid : Lids72 b.sheet.law.tax.d₂ r P)
    (cfg : Numbers72 b.sheet.law) (ht : Tuning72 b.sheet.law.phase h)
    (hy : 1 ≤ planeY F) : Outlet72 b P r := by
  by_cases hx : planeX F ≤ 5 ∧ planeY F = 1
  · exact (q.narrowGraph axis hv p hb v lid hx.2 hx.1).elim
  have hp : Parent P false := by simpa only [axis] using q.parent
  have hg := (q.cuts hv p).2.2.2.2.2.2
  have fg : FixedGraph P :=
    ⟨F,_,_,_,d,_,_,p,(v.lift.fits p.free).polar p.xy hy,v.graph.law,v.graph.live⟩
  refine ⟨.full,p.full (by omega),by simp,ParentCase.curve (k:=13)
    ⟨axis,hv,by decide,by decide,rfl,hg,fun h => by omega,fun h => by omega,
      fun h => by omega,?_,fun h => by omega,fun h => by omega,fun h => by omega,fun _ => fg⟩⟩
  intro _
  have hg' : 0 < r.G := lt_of_lt_of_le (by norm_num [Dual.val,Dual.unit,rat]) hg
  have hy' : 0 < b.sheet.law.tax.g₁ := by rcases cfg.tier with ⟨_,e⟩|e <;> omega
  refine ⟨hy',graphPay (r:=r) cfg hg' q.front ?_⟩
  have hl : ∃ κ₀, Accurate72 κ₀ b.sheet.law.tax.g₁ ∧ (κ₀ = 65865 ∨ κ₀ = 65000 ∧ h ≤ 1626) := by
    rcases cfg.tier with ⟨hu,hq⟩|hq
    · exact ⟨65000,.inr ⟨rfl,hq⟩,.inr ⟨rfl,by have hu := ht.value;unfold jetCeiling71 at hu;split_ifs at hu <;> omega⟩⟩
    exact ⟨65865,.inl ⟨rfl,hq⟩,.inl rfl⟩
  obtain ⟨κ₀,t₀,hf⟩ := hl
  have hx₀ : planeX F < p7000 := by
    exact_mod_cast ((q.cuts hv p).1.trans (mul_le_mul_of_nonneg_left q.degrees.2.1 (by norm_num))).trans_lt
      (show (4:ℚ)*2920 < p7000 by norm_num [p7000])
  obtain ⟨hi,hu,_,_,he⟩ := q.headroom axis hv p hb
  have hh := graph_count72 t₀ hf hx₀ hp hv p hy hb v.graph v.lift hi hu q.data q.span q.subset q.cover
  rw [(q.ordinary axis).1] at hh
  rw [←(q.ordinary axis).2.1]
  linarith only [hh,he]
end Iris71.Certificate.Corridor.Section.Live72
end
end
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable {b : QuotePanel} {H : Raw}
variable (q : Live72 g w t Γ h P r)
include q
open Echo Iris71.Height

theorem echoDues (axis : isAxis P = false) (total : 264940000000000000 = t.card)
    (e : Echo.Data P F) (v : InGraph P F H) (hg : r.G ≤ 668)
    {c : Tariff} (ht : Tuning72 c.phase h) (cfg : Numbers72 c)
    {κ₀ : ℕ} (hf : κ₀ = 65865 ∨ κ₀ = 65000 ∧ h ≤ 1626) :
    ∃ i j, Echo.Dues κ₀ c.phase r i j (Plane.fee θ (planeX F) (planeY F)) := by
  have hi : degreeI P = 0 := by
    have h₀ := e.law.linked_ratio e.host
    rw [e.second,Nat.cast_zero,zero_mul] at h₀
    exact (mul_eq_zero.mp h₀).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt e.first))
  have hr : 0 < degreeJ P := (mul_pos (show 0 < 2*θ-θ^2 by norm_num [θ])
    (mul_pos (show (0:ℚ) < (↑(1:ℕ):ℚ) by norm_num)
      (show (0:ℚ) < planeA F by exact_mod_cast e.first))).trans_le (e.law.lowerJ e.host.prime e.host.size e.plane)
  have hu := q.second
  norm_num [Lines.A] at hu
  have hm : degreeJ P ≤ 142*r.J := by linarith only [hu,q.degrees.1,q.degrees.2.2.2]
  have hj : degreeJ P ≤ 247000 := by linarith only [hm,q.right]
  obtain ⟨f,i,j,A,k,he⟩ := graph_jet_exists e.host v.graph
  have hs : 0 ≤ staticFee slots (fromJet f) := area_pos ..
  have h₁ : 1 ≤ j := by
    by_contra! h'
    rw [k.degreeJ_eq,show j = 0 by omega,Nat.cast_zero,zero_mul] at hr
    exact lt_irrefl _ hr
  have h₂ : staticFee slots (fromJet f) ≤ 247000 := by
    rw [k.degreeJ_eq] at hj
    exact (le_mul_of_one_le_left hs (show 1 ≤ (j:ℚ) by exact_mod_cast h₁)).trans hj
  have hl : degreeJ P = r.reverse72 := (q.ordinary axis).2.2
  refine ⟨j,_,e.price.trans (q.ordinary axis).1.le,hs,Nat.cast_nonneg _,hl.symm.trans k.degreeJ_eq,?_,?_,?_⟩
  · exact q.count.trans (Tuned.large_static72 hf e.host k he (last_second k e.law e.first) h₂
      q.data q.span.high q.subset q.cover)
  · intro hsmall
    have h₀ := Tuned.static_tuned q.data total q.span k.prime (fixed_jet _) hsmall q.subset
      (fun z hz => q.cover z hz _ k.mem)
    have hb : Tuned.trimRate 84060 ≤ 16/10000 * Census.scale := by
      norm_num [Tuned.trimRate,V,Census.scale]
    have h₁ := (q.count.trans h₀).trans (mul_le_mul_of_nonneg_right hb (pow_nonneg hs 3))
    apply le_of_mul_le_mul_right _ Census.scale_pos
    rw [mul_right_comm (16/10000:ℚ)]
    exact h₁
  have hjg : degreeG P * degreeJ P ≤ 668*(142*(1460-668/2)) := by
    have hu' : degreeJ P ≤ 142*(1460-r.G/2) := by
      linarith only [hu,q.right,q.back]
    rw [(q.ordinary axis).1]
    nlinarith only [mul_le_mul_of_nonneg_left hu' q.degrees.1,hg,sq_nonneg (r.G-668)]
  have ha := e.charge hi k ((q.ordinary axis).1.le.trans hg) hjg hr.le q.cover q.data ht q.subset cfg.weight
  rw [(q.ordinary axis).1,hl] at ha
  apply le_trans _ ha
  apply mul_le_mul_of_nonneg_left _ (reciprocal_nn _)
  have hx : (planeX F:ℚ) ≤ 61/20*r.G := by
    have h := e.price.trans q.base
    norm_num [Plane.fee,θ] at h
    linarith only [h,Nat.cast_nonneg (α:=ℚ) (planeY F),q.degrees.1]
  have hx' := mul_le_mul hx (hx.trans (mul_le_mul_of_nonneg_left hg (by norm_num)))
    (Nat.cast_nonneg _) (mul_nonneg (by norm_num) q.degrees.1)
  have hj' := mul_le_mul hm hj hr.le (hr.le.trans hm)
  rw [hl] at hj'
  have hres := q.reserve
  norm_num [Link.c,θ,Settlement.scale,Census.scale] at hres ⊢
  linarith only [hx',hj',hres,q.front,q.degrees.2.2.1,q.degrees.2.2.2]
end Iris71.Certificate.Corridor.Section.Live72
end
end
section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable {b : QuotePanel} {H : Raw}
variable (q : Live72 g w t Γ h P r)
include q

theorem echoRoute (axis : isAxis P = false) (total : 264940000000000000 = t.card)
    (hv : dim (planeIdeal P) = 3) (p : PlaneLaw P F d) (ha : 1 ≤ planeA F)
    (hb : planeB F = 0) (hy : 1 ≤ planeY F) (v : InGraph P F H) (lid : Lids72 b.sheet.law.tax.d₂ r P)
    (cfg : Numbers72 b.sheet.law) (ht : Tuning72 b.sheet.law.phase h) :
    Outlet72 b P r := by
  have hp : Parent P false := by simpa only [axis] using q.parent
  obtain rfl := Pin.graph_one hp p v hy
  have hl : ∃ κ₀, SleepFee72 κ₀ b.sheet.law.tax.d₂ ∧ (κ₀ = 65865 ∨ κ₀ = 65000 ∧ h ≤ 1626) := by
    rcases cfg.quiet with ⟨hu,hq⟩|hq
    · exact ⟨65000,.inr ⟨rfl,hq⟩,.inr ⟨rfl,by have hu := ht.value;unfold jetCeiling71 at hu;split_ifs at hu <;> omega⟩⟩
    exact ⟨65865,.inl ⟨rfl,hq⟩,.inl rfl⟩
  obtain ⟨κ₀,t₀,hf⟩ := hl
  have sn (hn : ¬ Iris71.Geo.Classified .full P) : planeY F = 1 ∧ planeX F ≤ 5 := by
    by_contra hx
    exact hn (p.full (by omega))
  have small (hn : ¬ Iris71.Geo.Classified .full P) : r.G ≤ 3 :=
    (q.ordinary axis).1.symm.le.trans (Pin.G_cap hp p v (sn hn).1 (sn hn).2)
  have hg : r.G ≤ 668 := by
    by_cases hh : Iris71.Geo.Classified .full P
    · exact (lid.full hh).1.trans (by norm_num)
    exact (small hh).trans (by norm_num)
  have hx : (planeX F:ℚ) ≤ 2100 := by
    have ht := (p.fee_le hp.size).trans q.base
    norm_num [Plane.fee,θ] at ht
    linarith only [hg,ht,Nat.cast_nonneg (α:=ℚ) (planeY F)]
  have hu := q.second
  norm_num [Lines.A] at hu
  have hj : degreeJ P ≤ 247000 := by linarith only [hu,q.degrees.1,q.right]
  have e : Echo.Data P F := ⟨hp,Echo.base_dim hp p v hb,hv,p,ha,hb,hy,by exact_mod_cast hx,
    (mul_le_mul hx hj (by rw [(q.ordinary axis).2.2];exact mul_nonneg (by norm_num [Lines.A]) (sub_nonneg.mpr q.back)) (by norm_num)).trans (by norm_num)⟩
  obtain ⟨i,j,hh⟩ := q.echoDues axis total e v hg ht cfg hf
  have loose : Loose72 r := ⟨q.degrees.1,(mul_nonneg (Dual.val_nn _) q.degrees.2.2.1).trans q.high.le,q.back⟩
  by_cases hf' : Iris71.Geo.Classified .full P
  · have fg : FixedGraph P :=
      ⟨F,_,_,_,1,_,_,p,(v.lift.fits p.free).polar p.xy hy,v.graph.law,v.graph.live⟩
    exact ⟨.full,hf',by simp,ParentCase.curve (k:=14)
      ⟨axis,hv,by decide,by decide,rfl,(q.cuts hv p).2.2.2.2.2.2,fun h => by omega,fun h => by omega,
        fun h => by omega,fun h => by omega,fun _ => (hh.bill loose hg (fun hκ => by
          rcases t₀ with ⟨_, hd₂⟩ | ⟨h65, _⟩
          · exact lid.highG hd₂ hf'
          · omega) cfg.limit (hf.imp_right And.left)).price loose t₀ cfg.linear,
        fun h => by omega,fun h => by omega,fun _ => fg⟩⟩
  exfalso
  refine (not_lt_of_ge (hh.low loose cfg.limit (e.one.trans (q.ordinary axis).1.le) (small hf') ?_)) q.wide
  have hx' : (planeX F:ℚ) ≤ 5 := by exact_mod_cast (sn hf').2
  norm_num [Plane.fee,θ,(sn hf').1]
  linarith only [hx']

theorem ordinaryRoute (axis : isAxis P = false) (total : 264940000000000000 = t.card)
    (lid : Lids72 b.sheet.law.tax.d₂ r P) (cfg : Numbers72 b.sheet.law) (ht : Tuning72 b.sheet.law.phase h) :
    Outlet72 b P r := by
  obtain ⟨hv,F,d,p⟩ := q.plane
  have hc := q.cuts hv p
  have hp : Parent P false := by simpa only [axis] using q.parent
  have hx₀ : planeX F < p7000 := by
    exact_mod_cast (hc.1.trans (mul_le_mul_of_nonneg_left q.degrees.2.1 (by norm_num))).trans_lt
      (show (4:ℚ)*2920 < p7000 by norm_num [p7000])
  have br := p.branch hp.prime (p.xy.trans_lt hx₀)
  by_cases hb : 1 ≤ planeB F
  · by_cases hy : 0 < planeY F
    · rcases br with hn|⟨H,v⟩
      · exact q.generalRoute axis hv p hb hn cfg ht
      exact q.graphRoute axis hv p hb v lid cfg ht hy
    exact q.generalRoute axis hv p hb (fun hn => (hy hn).elim) cfg ht
  have hz : planeB F = 0 := by omega
  obtain ⟨ha,hy⟩ := hc.2.2.2.1.resolve_left hb
  rcases br with hn|⟨H,v⟩
  · exfalso
    by_cases hg : r.G ≤ 900
    · exact q.reverseSmall axis hv p ha hz hy hn cfg ht hg
    have hw : planeY F = 1 ∧ planeX F ≤ 5 := by
      by_contra h'
      exact hg ((lid.full (p.full (by omega))).1.trans (by norm_num))
    exact q.narrowDormant hv p ha hz hw.1 hw.2 (le_of_not_ge hg)
  exact q.echoRoute axis total hv p ha hz hy v lid cfg ht
end Iris71.Certificate.Corridor.Section.Live72
end
end
section
set_option maxHeartbeats 9600000
set_option maxRecDepth 43000
namespace Iris71.Certificate.Corridor.Auction
open Iris71.Dual
def Ends72 (b : QuotePanel) : Prop :=
  b.stop ≤ b.sheet.tick b.sheet.n ∧ (b.sheet.row b.sheet.n).G ≤ 668*unit ∧ (b.sheet.row b.sheet.n).H ≤ 640*unit ∧ (b.sheet.row b.sheet.n).J ≤ 640*unit ∧ (b.sheet.law.tax.d₂ = 150000 → (b.sheet.row b.sheet.n).G ≤ 100*unit)
instance (b : QuotePanel) : Decidable (Ends72 b) := by unfold Ends72;infer_instance
theorem nextEnd {k : ℕ} {l : List Bin} {i : Bin}
    (h : Ends72 (venue k i))
    (next : ∀ j ∈ l, Ends72 (venue k j)) :
    ∀ j ∈ i::l, Ends72 (venue k j) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|u
  · exact h
  exact next j u
theorem endsBand0 : ∀ i ∈ Settlement.lane 0, Ends72 (venue 0 i) :=
  fun _ h => by simp [Settlement.lane] at h
theorem endsBand1 : ∀ i ∈ Settlement.lane 1, Ends72 (venue 1 i) :=
  fun _ h => by simp [Settlement.lane] at h
theorem endsBand2 : ∀ i ∈ Settlement.lane 2, Ends72 (venue 2 i) :=
  nextEnd (i:=b2_0) (show Ends72 panel96 from by decide +kernel) <|
  nextEnd (i:=b2_1) (show Ends72 panel19 from by decide +kernel) <|
  nextEnd (i:=b2_2) (show Ends72 panel45 from by decide +kernel) <|
  nextEnd (i:=b2_3) (show Ends72 panel71 from by decide +kernel) <|
  nextEnd (i:=b2_4) (show Ends72 panel97 from by decide +kernel) <|
  nextEnd (i:=b2_5) (show Ends72 panel20 from by decide +kernel) <|
  nextEnd (i:=b2_6) (show Ends72 panel46 from by decide +kernel) <|
  nextEnd (i:=b2_7) (show Ends72 panel72 from by decide +kernel) <|
  nextEnd (i:=b2_8) (show Ends72 panel98 from by decide +kernel) <|
  nextEnd (i:=b2_9) (show Ends72 panel21 from by decide +kernel) <|
  nextEnd (i:=b2_10) (show Ends72 panel47 from by decide +kernel) <|
  (by simp)
theorem endsBand3 : ∀ i ∈ Settlement.lane 3, Ends72 (venue 3 i) :=
  nextEnd (i:=b3_0) (show Ends72 panel73 from by decide +kernel) <|
  nextEnd (i:=b3_1) (show Ends72 panel99 from by decide +kernel) <|
  nextEnd (i:=b3_2) (show Ends72 panel22 from by decide +kernel) <|
  nextEnd (i:=b3_3) (show Ends72 panel48 from by decide +kernel) <|
  nextEnd (i:=b3_4) (show Ends72 panel74 from by decide +kernel) <|
  nextEnd (i:=b3_5) (show Ends72 panel100 from by decide +kernel) <|
  nextEnd (i:=b3_6) (show Ends72 panel23 from by decide +kernel) <|
  nextEnd (i:=b3_7) (show Ends72 panel49 from by decide +kernel) <|
  nextEnd (i:=b3_8) (show Ends72 panel75 from by decide +kernel) <|
  nextEnd (i:=b3_9) (show Ends72 panel101 from by decide +kernel) <|
  nextEnd (i:=b3_10) (show Ends72 panel24 from by decide +kernel) <|
  nextEnd (i:=b3_11) (show Ends72 panel50 from by decide +kernel) <|
  nextEnd (i:=b3_12) (show Ends72 panel76 from by decide +kernel) <|
  (by simp)
theorem endsBand4 : ∀ i ∈ Settlement.lane 4, Ends72 (venue 4 i) :=
  nextEnd (i:=b4_0) (show Ends72 panel102 from by decide +kernel) <|
  (by simp [Iris71.Certificate.Corridor.lane4])
theorem endsAt {k : ℕ} (hk : k ≤ 4) {i : Bin} (hi : i ∈ Settlement.lane k) :
    Ends72 (venue k i) := by
  interval_cases k
  · exact endsBand0 i hi
  · exact endsBand1 i hi
  · exact endsBand2 i hi
  · exact endsBand3 i hi
  · exact endsBand4 i hi
end Iris71.Certificate.Corridor.Auction
end

section
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section.Live72
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Iris71.Geo.Ruling Iris71.Geo.Flow Auction Iris71.Dual
open scoped Classical
variable {g : Decoders} {w : K} {t Γ : Finset K} {h : ℕ}
variable {P : Ideal R} {F : R} {r : Entry} {d : ℕ}
variable {b : QuotePanel} {H : Raw}

def AllGrades72 (b : QuotePanel) (P : Ideal R) (r : Entry) :=
  ∀ v, Admissible72 v P → (v = .back → Iris71.Geo.Classified .back P) → CapsAt b (WithGrade r v)

theorem lids (he : Ends72 b) (o : OpenGroup b r) (caps : AllGrades72 b P r) : Lids72 b.sheet.law.tax.d₂ r P := by
  have ht := o.2.1.le.trans (val_le.mpr he.1)
  have hg : Dual.val (b.sheet.row b.sheet.n).G ≤ 668 := by
    exact (val_le.mpr he.2.1).trans (by norm_num [Dual.val,Dual.unit,rat])
  have hh : Dual.val (b.sheet.row b.sheet.n).H ≤ 640 := by
    exact (val_le.mpr he.2.2.1).trans (by norm_num [Dual.val,Dual.unit,rat])
  have hj : Dual.val (b.sheet.row b.sheet.n).J ≤ 640 := by
    exact (val_le.mpr he.2.2.2.1).trans (by norm_num [Dual.val,Dual.unit,rat])
  constructor
  · intro h
    have u := caps .full h (by simp) _ le_rfl ht
    exact ⟨u.1.trans hg,u.2.1.trans hh,u.2.2.1.trans hj⟩
  · intro h
    exact (caps .front h (by simp) _ le_rfl ht).2.1.trans hj
  · intro h
    exact (caps .back trivial (fun _ => h) _ le_rfl ht).2.2.1.trans hj
  · intro hd₂ h
    have hg100 : Dual.val (b.sheet.row b.sheet.n).G ≤ 100 :=
      (val_le.mpr (he.2.2.2.2 hd₂)).trans (by norm_num [Dual.val,Dual.unit,rat])
    exact (caps .full h (by simp) _ le_rfl ht).1.trans hg100
end Iris71.Certificate.Corridor.Section.Live72
end
end

section
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical.Mixed.Numeric
open Iris71.Geo Iris71.Certificate
open Atlas71.Multi Iris71 Iris71.Geo
open Iris71.Certificate.Corridor Iris71.Certificate.Corridor.Section Iris71.Certificate.Corridor.Auction
open Iris71.Certificate.Corridor.Section.Live72
open scoped Classical

def MotionGrades72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut,
      let r := postedRow N C i plan.terms Δ cut P
      P ≠ ⊥ → OpenGroup (venue (band h m) i) r →
      AllGrades72 (venue (band h m) i) P r

def AxisGrades72 : Prop :=
  ∀ {g w t h m N rows i j}, (s : Scene g w t h m N rows i j) →
    ∀ cut, Assignment N ((panel h m).cost h*1000) (gateTime j) g w t cut →
    let C := (panel h m).cost h*1000
    let Δ := keepOnly N C i t cut
    let plan := pricing72 h m s.high
    ∀ P ∈ sponsors N C i Δ cut,
      let r := postedRow N C i plan.terms Δ cut P
      P ≠ ⊥ → OpenGroup (venue (band h m) i) r →
      Live72 g w t (fiber Δ (home N C i cut) P) h P r →
      AllGrades72 (venue (band h m) i) P r → isAxis P = true →
      Outlet72 (venue (band h m) i) P r

theorem shapeByGrades (motion : MotionGrades72) (axis : AxisGrades72) : Shape72 := by
  intro g w t h m N rows i j s cut sel
  let C := (panel h m).cost h*1000
  let Δ := keepOnly N C i t cut
  let plan := pricing72 h m s.high
  have ht : median < value i.stop := lt_of_eq_of_lt
    (show median=Settlement.mid by norm_num [median,Settlement.mid,value,Iris71.Certificate.rat]) s.safe.2.2.1
  have keep := sel.keep ht
  have q : Regular N C i j g w t Δ cut := ⟨sel,ht,keep.sub,keep.ok⟩
  have hk : band h m ≤ 4 := by unfold Atlas71.Physical.Mixed.Numeric.band;split_ifs <;> decide
  have loc := s.sel.located
  have he : 10751/1000 ≤ ((panel h m).slope:ℚ)/1000 := by
    unfold Atlas71.Physical.Mixed.Numeric.panel
    split_ifs <;> norm_num [Atlas71.Physical.Mixed.Numeric.panel0,Atlas71.Physical.Mixed.Numeric.panel1,
      Atlas71.Physical.Mixed.Numeric.panel2,Atlas71.Physical.Mixed.Numeric.panel3,Atlas71.Physical.Mixed.Numeric.panel4]
  intro _ _ _ P hp _ hn ho
  have cap := motion s cut sel P hp hn ho
  have u := q.live72 s.sel plan.limits s.data ⟨s.low,s.high⟩ he hp hn ho
  have c : Outlet72 (venue (band h m) i) P (postedRow N C i plan.terms Δ cut P) := by
    cases e : isAxis P with
    | true => exact axis s cut sel P hp hn ho u cap e
    | false =>
      obtain ⟨_,v,hv,hh⟩ := bandService h m s.high
      obtain ⟨_,_,h₁,h₂,h₃⟩ := (hh i loc.row).1
      have hz := jetCeiling71_mono hv
      have hjFrame := jetFrame72_mono hv
      exact u.ordinaryRoute e s.count (lids (endsAt hk loc.row) ho cap) (numbersAt hk loc.row)
        ⟨s.low,s.high,by omega,by omega,by omega⟩
  obtain ⟨v,hv,hb,hc⟩ := c
  exact ⟨v,hv,hc,cap v hv hb⟩
end Atlas71.Physical.Mixed.Numeric
end
end
