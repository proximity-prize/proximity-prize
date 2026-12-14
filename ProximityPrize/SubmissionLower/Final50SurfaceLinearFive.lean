import ProximityPrize.Benchmark.TargetLower
import ProximityPrize.SubmissionLower.Final50Price
import ProximityPrize.SubmissionLower.Low48BentSupport

set_option Elab.async false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 800000

namespace Final50SharedPrice

open K1_13 (Shape)
open Final50Price (BentCap addBent bentIntegral)
open Low48BentLattice (Chamber)

private def cube (F : ℤ → ℤ → ℤ → ℤ → ℤ) (p q r s t : BentCap) : ℤ :=
  ([p,q,r,s,t].sublists.foldl (fun acc boxes =>
    let x := boxes.foldl addBent (⟨0,0,0⟩, 0)
    acc + (-1 : ℤ) ^ (5 - boxes.length) * F x.1.b x.1.j x.1.t x.2) 0)

def signedFive := cube bentIntegral

private def δ (v : BentCap) (g : BentCap → ℤ) (x : BentCap) : ℤ :=
  g (addBent x v) - g x

private def diff4 (g : BentCap → ℤ) (p r s t : BentCap) : ℤ :=
  δ p (δ r (δ s (δ t g))) (⟨0,0,0⟩, 0)

private theorem addBent_right_comm (x u v : BentCap) :
    addBent (addBent x u) v = addBent (addBent x v) u := by
  rcases x with ⟨⟨xb, xj, xt⟩, xh⟩
  rcases u with ⟨⟨ub, uj, ut⟩, uh⟩
  rcases v with ⟨⟨vb, vj, vt⟩, vh⟩
  simp only [addBent, Shape.plus, Nat.add_right_comm]

private theorem δ_comm (u v : BentCap) (g : BentCap → ℤ) :
    δ u (δ v g) = δ v (δ u g) := by
  funext x
  unfold δ
  rw [addBent_right_comm x u v]
  ring

private theorem cube_eq_δ5 (g : BentCap → ℤ) (p q r s t : BentCap) :
    ([p,q,r,s,t].sublists.foldl (fun acc boxes =>
      acc + (-1 : ℤ) ^ (5 - boxes.length) * g (boxes.foldl addBent (⟨0,0,0⟩, 0))) 0) =
    δ p (δ q (δ r (δ s (δ t g)))) (⟨0,0,0⟩, 0) := by
  unfold δ
  simp only [List.sublists_cons, List.sublists_nil, List.bind_eq_flatMap, List.flatMap_cons,
    List.flatMap_nil, List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil,
    List.length_cons, List.length_nil]
  ring

private theorem cube_eq_diff4 (F : ℤ → ℤ → ℤ → ℤ → ℤ) (p q r s t : BentCap) :
    cube F p q r s t =
      diff4 (δ q (fun x => F x.1.b x.1.j x.1.t x.2)) p r s t := by
  unfold cube diff4
  have h := cube_eq_δ5 (fun x : BentCap => F x.1.b x.1.j x.1.t x.2) p q r s t
  rw [δ_comm q r, δ_comm q s, δ_comm q t] at h
  exact h

private theorem δ_add (v : BentCap) (f g : BentCap → ℤ) (x : BentCap) :
    δ v (fun y => f y + g y) x = δ v f x + δ v g x := by
  unfold δ; ring

private theorem δ_mul_const (v : BentCap) (c : ℤ) (f : BentCap → ℤ) (x : BentCap) :
    δ v (fun y => c * f y) x = c * δ v f x := by
  unfold δ; ring

private theorem diff4_add (f g : BentCap → ℤ) (p r s t : BentCap) :
    diff4 (fun y => f y + g y) p r s t = diff4 f p r s t + diff4 g p r s t := by
  unfold diff4
  have h1 : δ t (fun y => f y + g y) = fun y => δ t f y + δ t g y := funext (δ_add t f g)
  rw [h1]
  have h2 : δ s (fun y => δ t f y + δ t g y) = fun y => δ s (δ t f) y + δ s (δ t g) y := funext (δ_add s _ _)
  rw [h2]
  have h3 : δ r (fun y => δ s (δ t f) y + δ s (δ t g) y) = fun y => δ r (δ s (δ t f)) y + δ r (δ s (δ t g)) y := funext (δ_add r _ _)
  rw [h3]
  exact δ_add p _ _ _

private theorem diff4_mul_const (c : ℤ) (f : BentCap → ℤ) (p r s t : BentCap) :
    diff4 (fun y => c * f y) p r s t = c * diff4 f p r s t := by
  unfold diff4
  have h1 : δ t (fun y => c * f y) = fun y => c * δ t f y := funext (δ_mul_const t c f)
  rw [h1]
  have h2 : δ s (fun y => c * δ t f y) = fun y => c * δ s (δ t f) y := funext (δ_mul_const s c _)
  rw [h2]
  have h3 : δ r (fun y => c * δ s (δ t f) y) = fun y => c * δ r (δ s (δ t f)) y := funext (δ_mul_const r c _)
  rw [h3]
  exact δ_mul_const p c _ _

private structure LinForm where
  fn : BentCap → ℤ
  add_map : ∀ x y : BentCap, fn (addBent x y) = fn x + fn y
  zero_map : fn (⟨0,0,0⟩, 0) = 0

private def fB : LinForm := ⟨fun x => (x.1.b : ℤ), fun _ _ => by simp [addBent, Shape.plus], by simp⟩
private def fJ : LinForm := ⟨fun x => (x.1.j : ℤ), fun _ _ => by simp [addBent, Shape.plus], by simp⟩
private def fT : LinForm := ⟨fun x => (x.1.t : ℤ), fun _ _ => by simp [addBent, Shape.plus], by simp⟩
private def fH : LinForm := ⟨fun x => (x.2 : ℤ), fun _ _ => by simp [addBent, Shape.plus], by simp⟩
private def fU : LinForm := ⟨fun x => (x.1.b : ℤ) - (x.1.j : ℤ), fun _ _ => by simp [addBent, Shape.plus]; ring, by simp⟩
private def fV : LinForm := ⟨fun x => (x.1.j : ℤ) - 3 * (x.1.t : ℤ), fun _ _ => by simp [addBent, Shape.plus]; ring, by simp⟩
private def fW : LinForm := ⟨fun x => (x.1.t : ℤ) - 2 * (x.2 : ℤ), fun _ _ => by simp [addBent, Shape.plus]; ring, by simp⟩

private def perm4 (L1 L2 L3 L4 : LinForm) (p r s t : BentCap) : ℤ :=
  let a1 := L1.fn p; let b1 := L1.fn r; let c1 := L1.fn s; let d1 := L1.fn t
  let a2 := L2.fn p; let b2 := L2.fn r; let c2 := L2.fn s; let d2 := L2.fn t
  let a3 := L3.fn p; let b3 := L3.fn r; let c3 := L3.fn s; let d3 := L3.fn t
  let a4 := L4.fn p; let b4 := L4.fn r; let c4 := L4.fn s; let d4 := L4.fn t
  a1 * (b2 * (c3 * d4 + d3 * c4) + c2 * (b3 * d4 + d3 * b4) + d2 * (b3 * c4 + c3 * b4)) +
  b1 * (a2 * (c3 * d4 + d3 * c4) + c2 * (a3 * d4 + d3 * a4) + d2 * (a3 * c4 + c3 * a4)) +
  c1 * (a2 * (b3 * d4 + d3 * b4) + b2 * (a3 * d4 + d3 * a4) + d2 * (a3 * b4 + b3 * a4)) +
  d1 * (a2 * (b3 * c4 + c3 * b4) + b2 * (a3 * c4 + c3 * a4) + c2 * (a3 * b4 + b3 * a4))

private theorem diff4_lin4 (L1 L2 L3 L4 : LinForm) (p r s t : BentCap) :
    diff4 (fun x => L1.fn x * L2.fn x * L3.fn x * L4.fn x) p r s t = perm4 L1 L2 L3 L4 p r s t := by
  unfold diff4 δ perm4
  simp only [L1.add_map, L2.add_map, L3.add_map, L4.add_map,
    L1.zero_map, L2.zero_map, L3.zero_map, L4.zero_map, zero_add]
  ring

private theorem diff4_lin3 (L1 L2 L3 : LinForm) (p r s t : BentCap) :
    diff4 (fun x => L1.fn x * L2.fn x * L3.fn x) p r s t = 0 := by
  unfold diff4 δ
  simp only [L1.add_map, L2.add_map, L3.add_map, L1.zero_map, L2.zero_map, L3.zero_map, zero_add]
  ring

private theorem diff4_lin2 (L1 L2 : LinForm) (p r s t : BentCap) :
    diff4 (fun x => L1.fn x * L2.fn x) p r s t = 0 := by
  unfold diff4 δ
  simp only [L1.add_map, L2.add_map, L1.zero_map, L2.zero_map, zero_add]
  ring

private theorem diff4_lin1 (L1 : LinForm) (p r s t : BentCap) :
    diff4 (fun x => L1.fn x) p r s t = 0 := by
  unfold diff4 δ
  simp only [L1.add_map, L1.zero_map, zero_add]
  ring

private theorem perm4_nonneg (L1 L2 L3 L4 : LinForm) (p r s t : BentCap)
    (h1 : 0 ≤ L1.fn p ∧ 0 ≤ L1.fn r ∧ 0 ≤ L1.fn s ∧ 0 ≤ L1.fn t)
    (h2 : 0 ≤ L2.fn p ∧ 0 ≤ L2.fn r ∧ 0 ≤ L2.fn s ∧ 0 ≤ L2.fn t)
    (h3 : 0 ≤ L3.fn p ∧ 0 ≤ L3.fn r ∧ 0 ≤ L3.fn s ∧ 0 ≤ L3.fn t)
    (h4 : 0 ≤ L4.fn p ∧ 0 ≤ L4.fn r ∧ 0 ≤ L4.fn s ∧ 0 ≤ L4.fn t) :
    0 ≤ perm4 L1 L2 L3 L4 p r s t := by
  unfold perm4
  rcases h1 with ⟨_, _, _, _⟩; rcases h2 with ⟨_, _, _, _⟩
  rcases h3 with ⟨_, _, _, _⟩; rcases h4 with ⟨_, _, _, _⟩
  positivity

private def polyB (x : BentCap) : ℤ :=
  (4160 : ℤ) * (fH.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (8320 : ℤ) * (fW.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (5760 : ℤ) * (fW.fn x * fW.fn x * fH.fn x * fH.fn x)
  + (1440 : ℤ) * (fW.fn x * fW.fn x * fW.fn x * fH.fn x)
  + (2560 : ℤ) * (fV.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (3840 : ℤ) * (fV.fn x * fW.fn x * fH.fn x * fH.fn x)
  + (1440 : ℤ) * (fV.fn x * fW.fn x * fW.fn x * fH.fn x)
  + (480 : ℤ) * (fV.fn x * fV.fn x * fH.fn x * fH.fn x)
  + (480 : ℤ) * (fV.fn x * fV.fn x * fW.fn x * fH.fn x)

private def polyJ (x : BentCap) : ℤ :=
  (7040 : ℤ) * (fH.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (14080 : ℤ) * (fW.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (8880 : ℤ) * (fW.fn x * fW.fn x * fH.fn x * fH.fn x)
  + (1680 : ℤ) * (fW.fn x * fW.fn x * fW.fn x * fH.fn x)
  + (3520 : ℤ) * (fV.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (5280 : ℤ) * (fV.fn x * fW.fn x * fH.fn x * fH.fn x)
  + (1680 : ℤ) * (fV.fn x * fW.fn x * fW.fn x * fH.fn x)
  + (240 : ℤ) * (fV.fn x * fV.fn x * fH.fn x * fH.fn x)
  + (240 : ℤ) * (fV.fn x * fV.fn x * fW.fn x * fH.fn x)
  + (2560 : ℤ) * (fU.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (3840 : ℤ) * (fU.fn x * fW.fn x * fH.fn x * fH.fn x)
  + (1440 : ℤ) * (fU.fn x * fW.fn x * fW.fn x * fH.fn x)
  + (960 : ℤ) * (fU.fn x * fV.fn x * fH.fn x * fH.fn x)
  + (960 : ℤ) * (fU.fn x * fV.fn x * fW.fn x * fH.fn x)

private def polyT (x : BentCap) : ℤ :=
  (2560 : ℤ) * (fH.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (1280 : ℤ) * (fW.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (4160 : ℤ) * (fV.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (1920 : ℤ) * (fV.fn x * fW.fn x * fH.fn x * fH.fn x)
  + (2400 : ℤ) * (fV.fn x * fV.fn x * fH.fn x * fH.fn x)
  + (960 : ℤ) * (fV.fn x * fV.fn x * fW.fn x * fH.fn x)
  + (240 : ℤ) * (fV.fn x * fV.fn x * fV.fn x * fH.fn x)
  + (640 : ℤ) * (fU.fn x * fH.fn x * fH.fn x * fH.fn x)
  + (960 : ℤ) * (fU.fn x * fV.fn x * fH.fn x * fH.fn x)
  + (480 : ℤ) * (fU.fn x * fV.fn x * fV.fn x * fH.fn x)

private def rem3 (qb qj qt : ℤ) (x : BentCap) : ℤ :=
  (540 * qt^4 + -1200 * qj * qt^3 + 840 * qj^2 * qt^2 + -240 * qj^3 * qt + 1440 * qb * qt^3 + -1440 * qb * qj * qt^2 + 480 * qb * qj^2 * qt) * (fH.fn x)
  + (-480 * qt^3 + 960 * qj * qt^2 + -480 * qj^2 * qt + 240 * qj^3 + -1440 * qb * qt^2 + 960 * qb * qj * qt + -480 * qb * qj^2) * (fH.fn x * fH.fn x)
  + (160 * qt^2 + -320 * qj * qt + -480 * qj^2 + 640 * qb * qt + 640 * qb * qj) * (fH.fn x * fH.fn x * fH.fn x)
  + (2160 * qt^3 + -3600 * qj * qt^2 + 1680 * qj^2 * qt + -240 * qj^3 + 4320 * qb * qt^2 + -2880 * qb * qj * qt + 480 * qb * qj^2) * (fT.fn x * fH.fn x)
  + (-1440 * qt^2 + 1920 * qj * qt + -480 * qj^2 + -2880 * qb * qt + 960 * qb * qj) * (fT.fn x * fH.fn x * fH.fn x)
  + (3240 * qt^2 + -3600 * qj * qt + 840 * qj^2 + 4320 * qb * qt + -1440 * qb * qj) * (fT.fn x * fT.fn x * fH.fn x)
  + (-1200 * qt^3 + 1680 * qj * qt^2 + -720 * qj^2 * qt + -1440 * qb * qt^2 + 960 * qb * qj * qt) * (fJ.fn x * fH.fn x)
  + (960 * qt^2 + -960 * qj * qt + 720 * qj^2 + 960 * qb * qt + -960 * qb * qj) * (fJ.fn x * fH.fn x * fH.fn x)
  + (-3600 * qt^2 + 3360 * qj * qt + -720 * qj^2 + -2880 * qb * qt + 960 * qb * qj) * (fJ.fn x * fT.fn x * fH.fn x)
  + (840 * qt^2 + -720 * qj * qt + 480 * qb * qt) * (fJ.fn x * fJ.fn x * fH.fn x)
  + (1440 * qt^3 + -1440 * qj * qt^2 + 480 * qj^2 * qt) * (fB.fn x * fH.fn x)
  + (-1440 * qt^2 + 960 * qj * qt + -480 * qj^2) * (fB.fn x * fH.fn x * fH.fn x)
  + (4320 * qt^2 + -2880 * qj * qt + 480 * qj^2) * (fB.fn x * fT.fn x * fH.fn x)
  + (-1440 * qt^2 + 960 * qj * qt) * (fB.fn x * fJ.fn x * fH.fn x)

private theorem delta_q_bent (q : Shape) (x : BentCap) :
    δ (q, 0) (fun y => bentIntegral y.1.b y.1.j y.1.t y.2) x =
    (q.b : ℤ) * polyB x + (q.j : ℤ) * polyJ x + (q.t : ℤ) * polyT x + rem3 (q.b : ℤ) (q.j : ℤ) (q.t : ℤ) x := by
  unfold δ bentIntegral polyB polyJ polyT rem3 fU fV fW fB fJ fT fH
  simp only [addBent, Shape.plus, Nat.add_zero, Nat.cast_add]
  ring

private theorem diff4_rem3 (qb qj qt : ℤ) (p r s t : BentCap) :
    diff4 (rem3 qb qj qt) p r s t = 0 := by
  unfold rem3
  simp only [diff4_add, diff4_mul_const, diff4_lin3, diff4_lin2, diff4_lin1, mul_zero, add_zero]

private def cB (p r s t : BentCap) : ℤ :=
  (4160 : ℤ) * perm4 fH fH fH fH p r s t
  + (8320 : ℤ) * perm4 fW fH fH fH p r s t
  + (5760 : ℤ) * perm4 fW fW fH fH p r s t
  + (1440 : ℤ) * perm4 fW fW fW fH p r s t
  + (2560 : ℤ) * perm4 fV fH fH fH p r s t
  + (3840 : ℤ) * perm4 fV fW fH fH p r s t
  + (1440 : ℤ) * perm4 fV fW fW fH p r s t
  + (480 : ℤ) * perm4 fV fV fH fH p r s t
  + (480 : ℤ) * perm4 fV fV fW fH p r s t

private def cJ (p r s t : BentCap) : ℤ :=
  (7040 : ℤ) * perm4 fH fH fH fH p r s t
  + (14080 : ℤ) * perm4 fW fH fH fH p r s t
  + (8880 : ℤ) * perm4 fW fW fH fH p r s t
  + (1680 : ℤ) * perm4 fW fW fW fH p r s t
  + (3520 : ℤ) * perm4 fV fH fH fH p r s t
  + (5280 : ℤ) * perm4 fV fW fH fH p r s t
  + (1680 : ℤ) * perm4 fV fW fW fH p r s t
  + (240 : ℤ) * perm4 fV fV fH fH p r s t
  + (240 : ℤ) * perm4 fV fV fW fH p r s t
  + (2560 : ℤ) * perm4 fU fH fH fH p r s t
  + (3840 : ℤ) * perm4 fU fW fH fH p r s t
  + (1440 : ℤ) * perm4 fU fW fW fH p r s t
  + (960 : ℤ) * perm4 fU fV fH fH p r s t
  + (960 : ℤ) * perm4 fU fV fW fH p r s t

private def cT (p r s t : BentCap) : ℤ :=
  (2560 : ℤ) * perm4 fH fH fH fH p r s t
  + (1280 : ℤ) * perm4 fW fH fH fH p r s t
  + (4160 : ℤ) * perm4 fV fH fH fH p r s t
  + (1920 : ℤ) * perm4 fV fW fH fH p r s t
  + (2400 : ℤ) * perm4 fV fV fH fH p r s t
  + (960 : ℤ) * perm4 fV fV fW fH p r s t
  + (240 : ℤ) * perm4 fV fV fV fH p r s t
  + (640 : ℤ) * perm4 fU fH fH fH p r s t
  + (960 : ℤ) * perm4 fU fV fH fH p r s t
  + (480 : ℤ) * perm4 fU fV fV fH p r s t

private theorem diff4_polyB (p r s t : BentCap) : diff4 polyB p r s t = cB p r s t := by
  unfold polyB cB
  simp only [diff4_add, diff4_mul_const, diff4_lin4]

private theorem diff4_polyJ (p r s t : BentCap) : diff4 polyJ p r s t = cJ p r s t := by
  unfold polyJ cJ
  simp only [diff4_add, diff4_mul_const, diff4_lin4]

private theorem diff4_polyT (p r s t : BentCap) : diff4 polyT p r s t = cT p r s t := by
  unfold polyT cT
  simp only [diff4_add, diff4_mul_const, diff4_lin4]

theorem signed_five_coeffs_fast (q : Shape) (p r s t : BentCap) :
    signedFive p (q, 0) r s t = cB p r s t * q.b + cJ p r s t * q.j + cT p r s t * q.t := by
  unfold signedFive
  rw [cube_eq_diff4]
  have hfn : δ (q, 0) (fun y => bentIntegral y.1.b y.1.j y.1.t y.2) =
      (fun x => (q.b : ℤ) * polyB x + (q.j : ℤ) * polyJ x + (q.t : ℤ) * polyT x + rem3 q.b q.j q.t x) :=
    funext (delta_q_bent q)
  rw [hfn, diff4_add, diff4_add, diff4_add, diff4_mul_const, diff4_mul_const, diff4_mul_const,
    diff4_polyB, diff4_polyJ, diff4_polyT, diff4_rem3]
  ring

theorem signed_five_linear (q : Shape) (p r s t : BentCap) :
    signedFive p (q, 0) r s t = signedFive p (⟨1,0,0⟩, 0) r s t * q.b +
      signedFive p (⟨0,1,0⟩, 0) r s t * q.j + signedFive p (⟨0,0,1⟩, 0) r s t * q.t := by
  simp only [signed_five_coeffs_fast, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, zero_add, add_zero]

private theorem chamber_nonneg {x : BentCap} (hx : Chamber x) :
    0 ≤ fU.fn x ∧ 0 ≤ fV.fn x ∧ 0 ≤ fW.fn x ∧ 0 ≤ fH.fn x := by
  obtain ⟨hb, hj, ht⟩ := hx
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [fU, fV, fW, fH] <;> omega

theorem signed_five_nonneg (q : Shape) (p r s t : BentCap)
    (hp : Chamber p) (hr : Chamber r) (hs : Chamber s) (ht : Chamber t) :
    0 ≤ signedFive p (q, 0) r s t := by
  obtain ⟨hUp, hVp, hWp, hHp⟩ := chamber_nonneg hp
  obtain ⟨hUr, hVr, hWr, hHr⟩ := chamber_nonneg hr
  obtain ⟨hUs, hVs, hWs, hHs⟩ := chamber_nonneg hs
  obtain ⟨hUt, hVt, hWt, hHt⟩ := chamber_nonneg ht
  have hU : 0 ≤ fU.fn p ∧ 0 ≤ fU.fn r ∧ 0 ≤ fU.fn s ∧ 0 ≤ fU.fn t := ⟨hUp, hUr, hUs, hUt⟩
  have hV : 0 ≤ fV.fn p ∧ 0 ≤ fV.fn r ∧ 0 ≤ fV.fn s ∧ 0 ≤ fV.fn t := ⟨hVp, hVr, hVs, hVt⟩
  have hW : 0 ≤ fW.fn p ∧ 0 ≤ fW.fn r ∧ 0 ≤ fW.fn s ∧ 0 ≤ fW.fn t := ⟨hWp, hWr, hWs, hWt⟩
  have hH : 0 ≤ fH.fn p ∧ 0 ≤ fH.fn r ∧ 0 ≤ fH.fn s ∧ 0 ≤ fH.fn t := ⟨hHp, hHr, hHs, hHt⟩
  rw [signed_five_coeffs_fast]
  have hcB : 0 ≤ cB p r s t := by
    unfold cB
    repeat apply add_nonneg
    all_goals exact mul_nonneg (by norm_num) (perm4_nonneg _ _ _ _ p r s t (by assumption) (by assumption) (by assumption) (by assumption))
  have hcJ : 0 ≤ cJ p r s t := by
    unfold cJ
    repeat apply add_nonneg
    all_goals exact mul_nonneg (by norm_num) (perm4_nonneg _ _ _ _ p r s t (by assumption) (by assumption) (by assumption) (by assumption))
  have hcT : 0 ≤ cT p r s t := by
    unfold cT
    repeat apply add_nonneg
    all_goals exact mul_nonneg (by norm_num) (perm4_nonneg _ _ _ _ p r s t (by assumption) (by assumption) (by assumption) (by assumption))
  have hqb : (0 : ℤ) ≤ q.b := Int.natCast_nonneg _
  have hqj : (0 : ℤ) ≤ q.j := Int.natCast_nonneg _
  have hqt : (0 : ℤ) ≤ q.t := Int.natCast_nonneg _
  positivity


end Final50SharedPrice
