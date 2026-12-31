import ProximityPrize.SubmissionLower.P16TiltDepth

section PackP16TiltRank7113
set_option linter.all false
set_option Elab.async false

section UnitFastTilt107
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel.Tilt
open Finset Pine71.Swell
variable {a b c d e g h i j k l m n p q r s t u v w x y z R B G Z₀ : ℕ}

def reach3 (z h s : ℕ) := min (last3 z h s+1) (s+1-h)
def times2 (h s l r : ℤ) :=
  2*(h+1)*r + r*(r-1) + 2*(s+1)*(l+1-r) - 2*l*(l+1)

theorem multiplicity2 (z h s : ℕ) :
    2*(multiplicity z h s:ℤ) = times2 h s (last3 z h s) (reach3 z h s) := by
  let l := last3 z h s
  let r := min (l+1) (s+1-h)
  let v (j : ℕ) := last2 h s j+1
  let m := ∑ j ∈ range (l+1),v j
  have hr : r ≤ l+1 := min_le_left ..
  have piece (j : ℕ) (hj : j ∈ range (l+1)) :
      v j + 2*j + (if j < r then s+1 else 0) = s+1 + (if j < r then h+1+j else 0) := by
    rw [mem_range] at hj
    unfold v last2 r l last3 at *
    split <;> omega
  have e := sum_congr (s₁:=range (l+1)) rfl piece
  have filt : (range (l+1)).filter (· < r) = range r := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,filt,sum_add_distrib (f:=fun _ => s+1),←sum_filter,filt,
    sum_add_distrib (f:=fun _ => h+1),←mul_sum,sum_const,sum_const,sum_const,card_range,card_range] at e
  simp only [nsmul_eq_mul] at e
  have p := sum_range_id_mul_two (l+1)
  rw [Nat.add_sub_cancel] at p
  have q := sum_range_id_mul_two r
  have bal : 2*(h+1)*r + r*(r-1) + 2*(s+1)*(l+1-r) = 2*l*(l+1)+2*m := by
    have y := Nat.sub_add_cancel hr
    have w := congrArg (fun x => (s+1)*x) y
    unfold m
    zify at e p q w ⊢
    linear_combination -2*e + 2*p - q + 2*w

  rw [← coefficient]
  change 2*(m:ℤ) = times2 h s l r
  have v₀ : r*(r-1)+r = r*r := by
    cases r with
    | zero => simp
    | succ r => simp only [Nat.succ_sub_one];ring
  have e₀ : (↑(r*(r-1)):ℤ) = (r:ℤ)*(r-1) := by
    have e₁ := congrArg (Nat.cast : ℕ → ℤ) v₀
    rw [Nat.cast_add,Nat.cast_mul r r] at e₁
    linear_combination e₁
  have h₀ := congrArg (Nat.cast : ℕ → ℤ) bal
  rw [Nat.cast_add,Nat.cast_add,e₀] at h₀
  push_cast [Nat.cast_sub hr] at h₀
  unfold times2
  linear_combination -h₀

theorem divisors (n : ℕ) :
    2*(n*(n+1)/2) = n*(n+1) ∧ 6*(n*(n+1)*(n+2)/6) = n*(n+1)*(n+2) := by
  suffices h : ∃ x y, n*(n+1)=2*x ∧ n*(n+1)*(n+2)=6*y by
    obtain ⟨x,y,hx,hy⟩ := h
    omega
  induction n with
  | zero => exact ⟨0,0,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨x,y,hx,hy⟩ := ih
    refine ⟨x+n+1,y+x+n+1,?_,?_⟩
    · linear_combination hx
    · linear_combination hy + 3*hx

def times6 (s g c d h e : ℤ) :=
  6*(s+1)*(c+d*g+h*g)+3*d*(s*(s+1))+e*(s*(s+1)*(s+2))

theorem prices6 (s g c d h e : ℕ) :
    6*(↑((s+1)*(c+d*g+h*g)+d*(s*(s+1)/2)+e*(s*(s+1)*(s+2)/6)):ℤ) =
      times6 s g c d h e := by
  obtain ⟨f,g'⟩ := divisors s
  zify at f g'
  push_cast
  unfold times6
  linear_combination 3*(d:ℤ)*f + (e:ℤ)*g'

namespace Four
def token (a w z p R c d h e g : ℕ) := 12*(valueAt a w z p R c d h e g:ℤ)
theorem token_eq (a w z p R c d h e g : ℕ) :
    let x := min g p
    let y := min R (w-g)
    token a w z p R c d h e g =
      times2 x y (last3 z x y) (reach3 z x y)*times6 (a-g:ℕ) g c d h e := by
  dsimp only [token,valueAt]
  rw [←multiplicity2,←prices6,Nat.cast_mul]
  ring

theorem token_fits {f : ℕ → ℕ}
    (hg : LinearOn n f) (hs : LinearOn n (fun k => a-f k))
    (hx : LinearOn n (fun k => min (f k) p))
    (hy : LinearOn n (fun k => min R (w-f k)))
    (hl : LinearOn n (fun k => last3 z (min (f k) p) (min R (w-f k))))
    (hr : LinearOn n (fun k => reach3 z (min (f k) p) (min R (w-f k))))
    (c d h e : ℕ) : SeriesFit n 5 (fun k => token a w z p R c d h e (f k)) := by
  have fx := hx.fits
  have fy := hy.fits
  have L := hl.fits
  have V := hr.fits
  have S := hs.fits
  have F := hg.fits
  have A := ((((fixed 2).mul (fx.add (fixed 1))).mul V).add (V.mul (V.sub (fixed 1)))).add
    (((fixed 2).mul (fy.add (fixed 1))).mul ((L.add (fixed 1)).sub V))
  have A' := A.sub (((fixed 2).mul L).mul (L.add (fixed 1)))
  have T := S.add (fixed 1)
  have B := (((fixed 6).mul T).mul (((fixed c).add ((fixed d).mul F)).add ((fixed h).mul F))).add
    (((fixed 3).mul (fixed d)).mul (S.mul T))
  have B' := B.add ((fixed e).mul ((S.mul T).mul (S.add (fixed 2))))
  refine (A'.mul B').congr fun k _ => ?_
  exact token_eq ..

def Regular (a w z p R : ℕ) := w ≤ a ∧ R=2*z ∧ z≤p ∧ p≤R ∧ 2*R≤w

def strips (w z p R i j : ℕ) :=
  j≤z ∨ (z≤ i ∧ j≤p) ∨ (p≤ i ∧ j≤w-R) ∨
    (w-R≤ i ∧ j≤w+1-p) ∨ w+1-p≤ i

theorem strip (h₀ : Regular a w z p R) (h₁ : strips w z p R i j) (h₂ : j≤w+1)
    (c d h e : ℕ) :
    fifthPanel (token a w z p R c d h e) i j =
      720*∑ t ∈ Ico i j, token a w z p R c d h e t := by
  apply fifthPanel_eq
  intro r hr
  have reach (k : ℕ) (hk : k<many (j-i) 2 r) : i+r+2*k<j := by
    have := (within (by decide : 0<2) hr).mp hk
    omega
  rcases h₀ with ⟨ha,hR,hp,hp',hw⟩
  refine token_fits ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ _
  · exact ⟨↑(i+r),2,fun k _ => by dsimp only;omega⟩
  · refine ⟨↑(a-(i+r)),-2,fun k hk => ?_⟩
    have := reach k hk
    dsimp only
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

def rapidFull (a w z p R c d h e : ℕ) :=
  let f := token a w z p R c d h e
  (fifthPanel f 0 z + fifthPanel f z p + fifthPanel f p (w-R) +
    fifthPanel f (w-R) (w+1-p) + fifthPanel f (w+1-p) (w+1)).toNat / 8640

theorem rapidFull_eq (h₀ : Regular a w z p R) (c d h e : ℕ) :
    rapidFull a w z p R c d h e = full a w z p R c d h e := by
  obtain ⟨ha,hR,hp,hp',hw⟩ := h₀
  have hs := fun {i j} (hx : strips w z p R i j) (hy : j≤w+1) =>
    strip (show Regular a w z p R from ⟨ha,hR,hp,hp',hw⟩) hx hy c d h e
  dsimp only [rapidFull]
  rw [hs (i:=0) (j:=z) (Or.inl le_rfl) (by omega),
    hs (i:=z) (j:=p) (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩)) (by omega),
    hs (i:=p) (j:=w-R) (Or.inr (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩))) (by omega),
    hs (i:=w-R) (j:=w+1-p) (Or.inr (Or.inr (Or.inr (Or.inl ⟨le_rfl,le_rfl⟩)))) (by omega),
    hs (i:=w+1-p) (j:=w+1) (Or.inr (Or.inr (Or.inr (Or.inr le_rfl)))) le_rfl]
  repeat rw [←mul_add, sum_Ico_consecutive _ (by omega) (by omega)]
  rw [←range_eq_Ico,full,rectangle_eq]
  simp only [token,←mul_sum,←Nat.cast_sum]
  omega

end Four

def slabAt (m G B Z₀ j : ℕ) :=
  slab36 m (G+j:ℕ) (B-j:ℕ) (min ((B-j)/2) (Z₀-j)+1:ℕ)
theorem slabFits {f : ℕ → ℕ} (hd : LinearOn n (fun k => G+f k))
    (hx : LinearOn n (fun k => B-f k))
    (hn : LinearOn n (fun k => min ((B-f k)/2) (Z₀-f k)+1)) (m : ℕ) :
    SeriesFit n 5 (fun k => slabAt m G B Z₀ (f k)) := by
  have D := hd.fits
  have fx := hx.fits
  have N := hn.fits
  have M := fixed (n:=n) m
  have A := ((((fixed 3).mul M).mul (M.add (fixed 1))).add
    ((fixed 6).mul (D.sq.sub (M.mul D)))).add ((((fixed 3).mul (D.sub M)).mul fx))
  have A' := A.add (fx.mul (((fixed 2).mul fx).add (fixed 1)))
  have W := N.sub (fixed 1)
  have J := fx.add (fixed 1)
  have U := ((fixed 6).mul J).mul A'
  have V := ((fixed 3).mul (((fixed 2).mul A').add
    (J.mul (((fixed 5).mul fx).add (fixed 2))))).mul W
  have H := ((((fixed 18).mul fx).add (fixed 12)).mul W).mul (((fixed 2).mul N).sub (fixed 1))
  have P := ((fixed 24).mul N).mul W.sq
  obtain ⟨q,hq,eq⟩ := N.mul (((U.sub V).add H).sub P)
  exact ⟨q,hq.trans (by decide),eq⟩

theorem slab_panel (hh : j ≤ min B Z₀ + 1)
    (hc : j ≤ 2*Z₀+2-B ∨ 2*Z₀+2-B ≤ i) (m G : ℕ) :
    fifthPanel (slabAt m G B Z₀) i j =
      720*∑ t ∈ Ico i j, slabAt m G B Z₀ t := by
  apply fifthPanel_eq
  intro r hr
  have reach (k : ℕ) (hk : k<many (j-i) 2 r) : i+r+2*k<j := by
    have := (within (by decide : 0<2) hr).mp hk
    omega
  refine slabFits ?_ ?_ ?_ _
  · exact ⟨↑(G+(i+r)),2,fun k _ => by dsimp only;omega⟩
  · refine ⟨↑(B-(i+r)),-2,fun k hk => ?_⟩
    have := reach k hk
    dsimp only
    omega
  · rcases hc with hc|hc
    · refine ⟨↑((B-(i+r))/2+1),-1,fun k hk => ?_⟩
      have := reach k hk
      dsimp only
      omega
    · refine ⟨↑(Z₀-(i+r)+1),-2,fun k hk => ?_⟩
      have := reach k hk
      dsimp only
      omega

def quick36 (w z p R m : ℕ) :=
  let B := w+z-(2*R+2)
  let Z₀ := p+z-(R+1)
  let n := min B Z₀+1
  let l := min n (2*Z₀+2-B)
  let f := slabAt m (R+1-z) B Z₀
  (fifthPanel f 0 l + fifthPanel f l n) / 720

theorem totalSum (m G B Z₀ n : ℕ) :
    total36 m G B Z₀ n = ∑ j ∈ range n, slabAt m G B Z₀ j := by
  induction n with
  | zero => simp [total36]
  | succ n ih => rw [total36,ih,sum_range_succ];rfl

theorem quick36_eq (w z p R m : ℕ) : quick36 w z p R m = packed36 w z p R m := by
  let B := w+z-(2*R+2)
  let Z₀ := p+z-(R+1)
  let n := min B Z₀+1
  let l := min n (2*Z₀+2-B)
  let f := slabAt m (R+1-z) B Z₀
  change (fifthPanel f 0 l + fifthPanel f l n) / 720 = total36 m (R+1-z) B Z₀ n
  have h : l≤n := min_le_left ..
  rw [slab_panel (i:=0) (j:=l) (B:=B) (Z₀:=Z₀) h (Or.inl (min_le_right ..)),
    slab_panel (i:=l) (j:=n) (B:=B) (Z₀:=Z₀) le_rfl (by unfold l;omega),←mul_add,
    sum_Ico_consecutive _ (by omega) h,←range_eq_Ico,totalSum]
  omega

end Pine71.Bevel.Tilt
end
end UnitFastTilt107
end PackP16TiltRank7113
