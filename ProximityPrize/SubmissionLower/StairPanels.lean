import ProximityPrize.SubmissionLower.FastScalar29D
import ProximityPrize.SubmissionLower.P16TiltRank7113
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 12000000
set_option maxRecDepth 38000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Tilt.StairPanels
open Finset Pine71.Swell
variable {a w z p R L d b i j k n m g : ℕ}

theorem total_same (m G B Z₀ n : ℕ) :
    Aster71.Bevel.Tilt.total36 m G B Z₀ n = total36 m G B Z₀ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Aster71.Bevel.Tilt.total36,total36,ih];rfl

theorem packed_same (w z p R m : ℕ) :
    Aster71.Bevel.Tilt.packed36 w z p R m = quick36 w z p R m := by
  rw [quick36_eq]
  exact total_same ..

theorem twice_weight {e : ℕ} (he : d*(e+g) ≤ b) :
    2*(Aster71.Bevel.Tilt.weight b d g e : ℤ) =
    2*((e:ℤ)+1)*((b:ℤ)-(d:ℤ)*g) - d*((e:ℤ)+1)*e := by
  have H : d*e ≤ b-d*g := by rw [mul_add] at he;omega
  have J : d*g ≤ b := by rw [mul_add] at he;omega
  have C : d*((e+1)*e/2) ≤ (e+1)*(b-d*g) := by
    calc
      _ ≤ d*((e+1)*e) := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
      _ = (e+1)*(d*e) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ H
  have P := (divisors e).1
  rw [Nat.mul_comm e (e+1)] at P
  have Q := congrArg (Nat.cast : ℕ → ℤ) P
  unfold Aster71.Bevel.Tilt.weight
  rw [Nat.cast_sub C,Nat.cast_mul (e+1),Nat.cast_sub J,Nat.cast_mul d]
  push_cast at Q ⊢
  linear_combination -(d:ℤ)*Q

def token (a w z p R L d b g : ℕ) :=
  4*(Aster71.Bevel.Tilt.massAt a w z p R L d b g : ℤ)

theorem token_eq (hg : g ≤ a) (hn : d*a ≤ b) :
    let x := min g p
    let y := min R (w-g)
    let e := (Aster71.Bevel.Tilt.last0 a L g : ℤ)
    token a w z p R L d b g =
      times2 x y (last3 z x y) (reach3 z x y)*
        (2*(e+1)*((b:ℤ)-d*g)-d*(e+1)*e) := by
  have ha : d*(Aster71.Bevel.Tilt.last0 a L g+g) ≤ b :=
    (Nat.mul_le_mul_left _ (show Aster71.Bevel.Tilt.last0 a L g+g ≤ a by
      unfold Aster71.Bevel.Tilt.last0; omega)).trans hn
  dsimp only [token,Aster71.Bevel.Tilt.massAt]
  rw [←multiplicity2,←twice_weight ha,Nat.cast_mul]
  change 4*((multiplicity z (min g p) (min R (w-g)):ℤ)*_) = _
  ring

theorem token_fits {f : ℕ → ℕ}
    (hg : LinearOn n f) (hs : LinearOn n (fun k => Aster71.Bevel.Tilt.last0 a L (f k)))
    (hx : LinearOn n (fun k => min (f k) p))
    (hy : LinearOn n (fun k => min R (w-f k)))
    (hl : LinearOn n (fun k => last3 z (min (f k) p) (min R (w-f k))))
    (hr : LinearOn n (fun k => reach3 z (min (f k) p) (min R (w-f k))))
    (ha : ∀ k<n, f k ≤ a) (hn : d*a ≤ b) :
    SeriesFit n 5 (fun k => token a w z p R L d b (f k)) := by
  have fx := hx.fits
  have fy := hy.fits
  have U := hl.fits
  have V := hr.fits
  have S := hs.fits
  have F := hg.fits
  have A := ((((fixed 2).mul (fx.add (fixed 1))).mul V).add (V.mul (V.sub (fixed 1)))).add
    (((fixed 2).mul (fy.add (fixed 1))).mul ((U.add (fixed 1)).sub V))
  have A' := A.sub (((fixed 2).mul U).mul (U.add (fixed 1)))
  have T := S.add (fixed 1)
  have B := (((fixed 2).mul T).mul ((fixed b).sub ((fixed d).mul F))).sub (((fixed d).mul T).mul S)
  have Q := (A'.mul B).congr (g:=fun k => token a w z p R L d b (f k))
    fun k hk => token_eq (ha k hk) hn
  obtain ⟨P,hP,hval⟩ := Q
  exact ⟨P,hP.trans (by decide),hval⟩

def Valid (a w z p R L : ℕ) : Prop :=
  w ≤ a ∧ 2*z ≤ R ∧ R ≤ 2*z+1 ∧ z<p ∧ p≤R ∧ p+R≤w ∧
  2*w≤L ∧ w+1-p≤ L-a ∧ L-a≤w+1

def strips (w z p R i j : ℕ) :=
  j≤z+1 ∨ (z+1≤ i ∧ j≤p) ∨ (p≤ i ∧ j≤w-R) ∨
    (w-R≤ i ∧ j≤w+1-p) ∨ w+1-p≤ i

theorem strip (h₀ : Valid a w z p R L) (h₁ : strips w z p R i j) (h₂ : j≤w+1)
    (h₃ : j≤ L-a ∨ L-a≤ i) (hn : d*a≤b) :
    fifthPanel (token a w z p R L d b) i j =
      720*∑ t ∈ Ico i j, token a w z p R L d b t := by
  apply fifthPanel_eq
  intro r hr
  have reach (k : ℕ) (hk : k<many (j-i) 2 r) : i+r+2*k<j := by
    have := (within (by decide : 0<2) hr).mp hk
    omega
  rcases h₀ with ⟨ha,hR,hR',hp,hp',hw,hL,hP,hW⟩
  refine token_fits ?_ ?_ ?_ ?_ ?_ ?_ ?_ hn
  · exact ⟨↑(i+r),2,fun k _ => by dsimp only;omega⟩
  · rcases h₃ with v|v
    · refine ⟨↑(a-(i+r)),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [Aster71.Bevel.Tilt.last0]
      omega
    · refine ⟨↑(L-2*(i+r)),-4,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [Aster71.Bevel.Tilt.last0]
      omega

  · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
    · refine ⟨↑(min (i+r) p),2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min (i+r) p),2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min (i+r) p),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min (i+r) p),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min (i+r) p),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
  · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
    · refine ⟨↑(min R (w-(i+r))),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min R (w-(i+r))),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min R (w-(i+r))),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min R (w-(i+r))),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(min R (w-(i+r))),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
  · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
    · refine ⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),-1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(last3 z (min (i+r) p) (min R (w-(i+r)))),-1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
  · rcases h₁ with v|⟨v,v'⟩|⟨v,v'⟩|⟨v,v'⟩|v
    · refine ⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega
    · refine ⟨↑(reach3 z (min (i+r) p) (min R (w-(i+r)))),0,fun k hk => ?_⟩
      have := reach k hk
      dsimp only [reach3,last3]
      omega

  · intro k hk
    have := reach k hk
    omega

def panels (a w z p R L d b : ℕ) :=
  let f := token a w z p R L d b
  (fifthPanel f 0 (z+1) + fifthPanel f (z+1) p + fifthPanel f p (w-R) +
   fifthPanel f (w-R) (w+1-p) + fifthPanel f (w+1-p) (L-a) + fifthPanel f (L-a) (w+1)).toNat / 2880

theorem fastVolume (h : Valid a w z p R L) (hn : d*a ≤ b) :
    Aster71.Bevel.Tilt.volume a w z p R L d b = panels a w z p R L d b := by
  have hs := fun {i j} (hx : strips w z p R i j) (hy : j≤w+1) (ht : j≤ L-a ∨ L-a≤ i) =>
    strip h hx hy ht hn
  rcases h with ⟨ha,hR,hR',hp,hp',hw,hL,hP,hW⟩
  rw [Aster71.Bevel.Tilt.mass ha hL hn]
  dsimp only [panels]
  rw [hs (i:=0) (j:=z+1) (Or.inl le_rfl) (by omega) (by omega),
    hs (i:=z+1) (j:=p) (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩)) (by omega) (by omega),
    hs (i:=p) (j:=w-R) (Or.inr (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩))) (by omega) (by omega),
    hs (i:=w-R) (j:=w+1-p) (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩)))) (by omega) (by omega),
    hs (i:=w+1-p) (j:=L-a) (Or.inr (Or.inr (Or.inr (Or.inr le_rfl)))) hW (Or.inl le_rfl),
    hs (i:=L-a) (j:=w+1) (Or.inr (Or.inr (Or.inr (Or.inr hP)))) le_rfl (Or.inr le_rfl)]
  repeat rw [←mul_add, sum_Ico_consecutive _ (by omega) (by omega)]
  rw [←range_eq_Ico]
  simp only [token,←mul_sum,←Nat.cast_sum]
  omega

end Pine71.Bevel.Tilt.StairPanels
end

