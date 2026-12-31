import ProximityPrize.Benchmark.TargetLower

namespace Pine71.Swell

/-- From label degree lo up to but excluding stop, pay the cost of the
upper endpoint in each band, once for every label degree in the band. -/
inductive Bands (good : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop where
  | nil (n : ℕ) : Bands good n n 0
  | cons {lo j stop r c : ℕ} (hle : lo ≤ j) (hlt : j < stop)
      (valid : good j r) (tail : Bands good (j+1) stop c) :
      Bands good lo stop ((j+1-lo)*r+c)

namespace Bands
variable {good good' : ℕ → ℕ → Prop} {lo j stop r c : ℕ}

theorem single (h : good j r) : Bands good 0 (j+1) ((j+1)*r) := by
  simpa using cons (Nat.zero_le j) (Nat.lt_succ_self j) h (nil (j+1))

theorem map (h : Bands good lo stop c)
    (f : ∀ i x, lo ≤ i → i < stop → good i x → good' i x) :
    Bands good' lo stop c := by
  induction h with
  | nil n => exact nil n
  | cons ha hb v _ ih =>
    exact cons ha hb (f _ _ ha hb v) (ih fun i x hl hu => f i x (by omega) hu)

end Bands
end Pine71.Swell
