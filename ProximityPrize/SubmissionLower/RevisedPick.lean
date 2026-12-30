import ProximityPrize.SubmissionLower.RevisedInvoice
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Certificate.Corridor.Section
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Iris71.Geo Auction Settlement
open scoped Classical
variable {N : Net Ω (Fin 5)} {C G M k f e h : ℕ} {L : Layers (value M)}
variable {g : Decoders} {w : K} {Γ Δ : Finset K} {cut : K → Ideal R}
variable {i j : Bin} {A : Ideal R} {E : ℚ}

/-- A projection can only be used if the residual count pays the required rate. -/
def assign (D : Certificate.Interval.Terms E) (P : Ideal R) (r : Dual.Entry) : Dual.Family :=
  if P = ⊥ then .base
  else if firstProjection.lens.Screen D.h P ∧ D.h.f*r.H ≤ r.N then
    if baseProjection.Screen D.g P ∧ D.g.f*r.G ≤ r.N then .full else .front
  else .base

theorem assign_ok (D : Certificate.Interval.Terms E) (P : Ideal R) (r : Dual.Entry) :
    let z := {r with family := assign D P r}
    (z.g ≠ 0 → baseProjection.Screen D.g P ∧ D.g.f*z.g ≤ z.N) ∧
    (z.h ≠ 0 → firstProjection.lens.Screen D.h P ∧ D.h.f*z.h ≤ z.N) := by
  dsimp only [Dual.Entry.g,Dual.Entry.h,assign]
  split_ifs <;> simp_all [Dual.Family.useG,Dual.Family.useH]

def choose (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (D : Certificate.Interval.Terms E)
    (Δ : Finset K) (cut : K → Ideal R) (P : Ideal R) : Dual.Family :=
  assign D P (registerRow N C i E Δ cut (fun _ => .base) P)

def postedRow (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (D : Certificate.Interval.Terms E)
    (Δ : Finset K) (cut : K → Ideal R) :=
  registerRow N C i E Δ cut (choose N C i D Δ cut)

theorem postings_active (N : Net Ω (Fin 5)) (C : ℕ) (i : Bin) (D : Certificate.Interval.Terms E)
    (Δ : Finset K) (cut : K → Ideal R) :
    ActiveDirections D (sponsors N C i Δ cut) (postedRow N C i D Δ cut) := by
  have hr (P : Ideal R) : postedRow N C i D Δ cut P =
      let z := registerRow N C i E Δ cut (fun _ => .base) P
      {z with family := assign D P z} := by
    by_cases hp : P = ⊥
    · simp only [postedRow,registerRow,assign,ite_eq_left hp]
    simp only [postedRow,choose,registerRow,ite_eq_right hp]
  constructor
  · intro P _
    rw [hr]
    exact (assign_ok D P _).1
  · intro P _
    rw [hr]
    exact (assign_ok D P _).2
end Iris71.Certificate.Corridor.Section
end
end
