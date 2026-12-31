import ProximityPrize.SubmissionLower.FS16FastScalar29A
set_option Elab.async false

/- TiltRim7113 -/
set_option linter.all false
section
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

/-!
# Exact fourth-cap correction

Each unit of gain removes one coefficient from the base cost. Index the
units by k from 1 to the smaller of the gain and the base cost. Lowering
the fourth cap discards some monomials and also some units of gain.

The units that disappear are enumerated by removed triples (B,C,D).
Those of level q=0 form the lower bands. For q positive, put
t = min(c,z-d,⌊q/2⌋) and δ = min(z-d,⌊q/2⌋)-t. The new exponent D is d+δ,
and C+2D equals c+2d+q-t, the first fourth cap allowing the unit. The
remaining choices form two sides of a rectangle with their shared
corner counted once. The maps walk and retrace certify these counts.

Finally move the overlapping layers by (b,c,d) ↦ (b-r,c-r,d+r).
A reflection in the first coordinate cancels the linear remainder.
This gives the integer rebate used in all three interpolation profiles.
-/

noncomputable section
namespace FS16Aster71.Bevel.Tilt
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a w z p R L m i j d s q e b c f t k h x : ℕ}

def levelQ (w i b c d k : ℕ) :=
  max (k-i) (k+(k-(w-(2*c+3*d)))-(w-(b+2*c+3*d)))

def depthT (z c d q : ℕ) := min c (min (z-d) (q/2))

theorem old_gain (hw : b+2*c+3*d ≤ w) (he : z ≥ d) (hp : c+d ≤ p)
    (hq : q = levelQ w i b c d k) :
    k ≤ Tickets.pairedGain i b c (w-(b+2*c+3*d)) (z-d) (p-(c+d)) ↔
      3*q ≤ 2*k ∧ 2*q ≤ k+min (z-d) (p-(c+d)) ∧
      q ≤ p-(c+d)+min (z-d) (p-(c+d)) ∧ k ≤ w-(2*c+3*d)+min c (min (z-d) (p-(c+d))) := by
  unfold levelQ at hq
  unfold Tickets.pairedGain Tickets.gain Tickets.limit
  dsimp only
  simp only [le_min_iff,Nat.le_div_iff_mul_le (by decide : 0 < 4),Nat.le_div_iff_mul_le
    (by decide : 0 < 3),Nat.le_div_iff_mul_le (by decide : 0 < 2)]
  have hs : w-(2*c+3*d) = w-(b+2*c+3*d)+b := by omega
  rw [hs] at hq ⊢
  generalize w-(b+2*c+3*d) = v at hq ⊢
  generalize min (z-d) (p-(c+d)) = r
  generalize p-(c+d) = u
  clear hw he hp
  constructor
  · intro h
    repeat' apply And.intro
    all_goals omega
  intro h
  repeat' apply And.intro
  all_goals omega

theorem new_gain (hw : b+2*c+3*d ≤ w) (hq : q = levelQ w i b c d k)
    (ho : k ≤ Tickets.pairedGain i b c (w-(b+2*c+3*d)) (z-d) (p-(c+d))) :
    c+2*d ≤ R ∧ k ≤ Tickets.Fourth.capGain i b c (w-(b+2*c+3*d))
      (z-d) (p-(c+d)) (R-(c+2*d)) ↔ c+2*d+q-depthT z c d q ≤ R := by
  have hs : w-(2*c+3*d) = w-(b+2*c+3*d)+b := by omega
  unfold levelQ at hq
  rw [hs] at hq
  unfold Tickets.Fourth.capGain depthT
  dsimp only
  rw [le_min_iff,and_iff_right ho]
  generalize w-(b+2*c+3*d) = v at hq ⊢
  generalize z-d = e
  clear hw ho
  omega
end FS16Aster71.Bevel.Tilt
end

noncomputable section
namespace FS16Aster71.Bevel.Tilt
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a w z p R L m i j d s q e b c f t k h : ℕ} {x : Shape}
structure Rim (a w z p R m : ℕ) : Prop where
  room : m+w ≤ a+R
  broad : 2*w ≤ m+R
  first : 2*z ≤ R
  second : p ≤ R
  third : 3*z ≤ w
  top : R+1 ≤ p+z
  side : 2*R+2 ≤ w+z

abbrev Triple := ℕ × ℕ × ℕ
def dropped (w z p R : ℕ) : Finset Triple :=
  (range (w+1) ×ˢ range (w+1) ×ˢ range (w+1)).filter fun ⟨b,c,d⟩ =>
    b+2*c+3*d ≤ w ∧ d ≤ z ∧ c+d ≤ p ∧ R < c+2*d

theorem mem_drop : (b,c,d) ∈ dropped w z p R ↔
    b+2*c+3*d ≤ w ∧ d ≤ z ∧ c+d ≤ p ∧ R < c+2*d := by
  simp only [dropped,mem_filter,mem_product,mem_range]
  omega

def useOld (w z p m : ℕ) (x : Shape) :=
  min (m-x 0) (Tickets.pairedGain (x 0) (x 1) (x 2) (w-(x 1+2*x 2+3*x 3)) (z-x 3) (p-(x 2+x 3)))
def useNew (w z p R m : ℕ) (x : Shape) :=
  if x 2+2*x 3 ≤ R then
    min (m-x 0) (Tickets.Fourth.capGain (x 0) (x 1) (x 2) (w-(x 1+2*x 2+3*x 3))
      (z-x 3) (p-(x 2+x 3)) (R-(x 2+2*x 3))) else 0

abbrev Token := Σ _x : Shape,ℕ
def vanished (a w z p R m : ℕ) : Finset Token :=
  (Hinge.pool a w z p).sigma fun x =>
    Ico (useNew w z p R m x) (useOld w z p m x)

theorem vanish_mem : (⟨vec i b c d,k⟩ : Token) ∈ vanished a w z p R m ↔
    i+b+c+d ≤ a ∧ b+2*c+3*d ≤ w ∧ d ≤ z ∧ c+d ≤ p ∧ i+(k+1) ≤ m ∧
    let q := levelQ w i b c d (k+1)
    3*q ≤ 2*(k+1) ∧ 2*q ≤ k+1+min (z-d) (p-(c+d)) ∧
    q ≤ p-(c+d)+min (z-d) (p-(c+d)) ∧ k+1 ≤ w-(2*c+3*d)+min c (min (z-d) (p-(c+d))) ∧
    R < c+2*d+q-depthT z c d q := by
  rw [vanished,mem_sigma,Hinge.inside,mem_Ico,deg_eq,ord_eq]
  change (_ ∧ _ ∧ _ ∧ _) ∧ _ ↔ _
  simp only [useNew,useOld]
  change (i+b+c+d ≤ a ∧ b+2*c+3*d ≤ w ∧ d ≤ z ∧ c+d ≤ p) ∧
    (if c+2*d ≤ R then min (m-i) (Tickets.Fourth.capGain i b c (w-(b+2*c+3*d))
      (z-d) (p-(c+d)) (R-(c+2*d))) else 0) ≤ k ∧
      k < min (m-i) (Tickets.pairedGain i b c (w-(b+2*c+3*d)) (z-d) (p-(c+d))) ↔ _
  rw [lt_min_iff,Nat.lt_iff_add_one_le (m:=k) (n:=Tickets.pairedGain ..)]
  constructor
  · rintro ⟨⟨ha,hw,hz,hp⟩,hn,hm,hk⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (old_gain hw hz hp rfl).mp hk
    refine ⟨ha,hw,hz,hp,by omega,h₁,h₂,h₃,h₄,lt_of_not_ge fun hg => ?_⟩
    obtain ⟨hc,hd⟩ := (new_gain hw rfl hk).mpr hg
    rw [if_pos hc] at hn
    omega
  rintro ⟨ha,hw,hz,hp,hm,h₁,h₂,h₃,h₄,hh⟩
  have hk := (old_gain hw hz hp rfl).mpr ⟨h₁,h₂,h₃,h₄⟩
  refine ⟨⟨ha,hw,hz,hp⟩,?_,by omega,hk⟩
  split
  next hc =>
    by_contra! hd
    exact hh.not_ge ((new_gain hw rfl hk).mp ⟨hc,by omega⟩)
  exact Nat.zero_le _

theorem vec_id (x : Shape) : vec (x 0) (x 1) (x 2) (x 3) = x := by
  ext r
  fin_cases r <;> rfl
end FS16Aster71.Bevel.Tilt
end

noncomputable section
namespace FS16Aster71.Bevel.Tilt
open Finset
variable {a w z p R m i b c d B C D L l k q t δ v r : ℕ}

def tooth (z C D v : ℕ) := min (z-D) (min v C/2)
def slots (m w z B C D v : ℕ) :=
  m+1+3*B+min (tooth z C D v) B-(2*(w-(2*C+3*D))+2*v)

theorem turn_forward (ht : t = min c (min (z-d) (q/2)))
    (hj : δ = min (z-d) (q/2)-t) (hz : d ≤ z)
    (hc : C = c+q-t-2*δ) (hd : D = d+δ) (hv : v = q-δ) :
    δ = v-C ∧ t = tooth z C D v ∧ q = v+δ ∧
    c+q = C+t+2*δ ∧ D ≤ z ∧ v ≤ C+D ∧ (0 < q → 1 ≤ v) := by
  unfold tooth
  repeat' apply And.intro
  all_goals omega

theorem turn_back (ht : t = tooth z C D v) (hj : δ = v-C) (hz : D ≤ z)
    (hv : v ≤ C+D) (hc : c = C+2*δ+t-(v+δ)) (hd : d = D-δ) :
    t = min c (min (z-d) ((v+δ)/2)) ∧ δ = min (z-d) ((v+δ)/2)-t ∧
    c+(v+δ) = C+t+2*δ ∧ D = d+δ ∧ d ≤ z := by
  unfold tooth at ht
  repeat' apply And.intro
  all_goals omega

theorem face_forward (hw : b+2*c+3*d ≤ w) (hk : 1 ≤ k)
    (hq : q = levelQ w i b c d k)
    (h₁ : 3*q ≤ 2*k) (h₂ : 2*q ≤ k+min (z-d) (p-(c+d)))
    (h₃ : q ≤ p-(c+d)+min (z-d) (p-(c+d)))
    (h₄ : k ≤ w-(2*c+3*d)+min c (min (z-d) (p-(c+d))))
    (hp : c+d ≤ p) (ht : t = min c (min (z-d) (q/2)))
    (hj : δ = min (z-d) (q/2)-t)
    (hc : c+q = C+t+2*δ) (hd : D = d+δ)
    (hb : B = w-(2*c+3*d)+t-k) :
    B+2*C+3*D ≤ w ∧ C+D ≤ p ∧ k+B = w-(2*c+3*d)+t := by
  have hh : k ≤ w-(2*c+3*d)+t := by
    unfold levelQ at hq
    omega
  have h₅ : 2*q ≤ k+t+δ := by omega
  have h₆ : q ≤ p-(c+d)+t+δ := by omega
  omega

theorem face_back (hw : B+2*C+3*D ≤ w) (hp : C+D ≤ p)
    (ht : t = min c (min (z-d) (q/2))) (hj : δ = min (z-d) (q/2)-t)
    (hc : c+q = C+t+2*δ) (hd : D = d+δ)
    (hk : k = w-(2*c+3*d)+t-B) (hx : 1 ≤ q) :
    2*c+3*d ≤ w ∧ c+d ≤ p ∧ 1 ≤ k ∧ k+B = w-(2*c+3*d)+t ∧
    3*q ≤ 2*k ∧ 2*q ≤ k+min (z-d) (p-(c+d)) ∧
    q ≤ p-(c+d)+min (z-d) (p-(c+d)) ∧ k ≤ w-(2*c+3*d)+min c (min (z-d) (p-(c+d))) := by
  have ha : 2*t+2*δ ≤ q := by omega
  have hb : 2*q ≤ k+t+δ := by omega
  have hh : q ≤ p-(c+d)+t+δ := by omega
  repeat' apply And.intro
  all_goals omega
end FS16Aster71.Bevel.Tilt
end

noncomputable section
namespace FS16Aster71.Bevel.Tilt
open Finset
variable {a w z p R m i b c d B C D L l k q t δ v r A F : ℕ}

def width (w c d k q : ℕ) :=
  let L := w-(2*c+3*d)
  L-(k-q+(k-L))

theorem corner_width (hw : b+2*c+3*d ≤ w) (hi : i+k ≤ m)
    (hq : q = levelQ w i b c d k) (hk : q ≤ k) (hv : 0 < q)
    (hf : F = width w c d k q) (ha : A = k-q) (hr : r = b+i-A) :
    r ≤ F+m-k-A ∧ b = min r F ∧ i = A+(r-min r F) := by
  unfold levelQ at hq
  unfold width at hf
  dsimp only at hf
  omega

theorem corner_slot (h₁ : m+w ≤ a+R) (h₂ : 2*w ≤ m+R)
    (hc : c+q = C+t+2*δ) (hd : D = d+δ) (hy : R < C+2*D)
    (hw : B+2*C+3*D ≤ w) (hk : k+B = w-(2*c+3*d)+t)
    (ht : t ≤ c) (hj : 2*t+2*δ ≤ q) (hv : q = v+δ)
    (hf : F = width w c d k q) (ha : A = k-q) :
    2*c+3*d ≤ w ∧ q ≤ k ∧ 2*k ≤ m+q ∧ F+A+(k-(w-(2*c+3*d))) = w-(2*c+3*d) ∧
    m-k+F+c+d ≤ a ∧
    F+m-k-A+1+2*(w-(2*C+3*D))+2*v = m+1+3*B+min t B := by
  have h : 2*c+3*d ≤ w := by omega
  have h₃ : 2*q ≤ k+t+δ := by omega
  have h₄ : 2*k ≤ m+q := by omega
  unfold width at hf
  dsimp only at hf
  have h₅ : F+A+(k-(w-(2*c+3*d))) = w-(2*c+3*d) := by omega
  exact ⟨h,by omega,h₄,h₅,by omega,by omega⟩

theorem recover_slot (hw : 2*c+3*d ≤ w) (hk : q ≤ k) (hm : 2*k ≤ m+q)
    (hf : F+A+(k-(w-(2*c+3*d))) = w-(2*c+3*d))
    (ha : A = k-q) (hg : m-k+F+c+d ≤ a) (hr : r ≤ F+m-k-A)
    (hb : b = min r F) (hi : i = A+(r-min r F)) :
    q = levelQ w i b c d k ∧ i+b+c+d ≤ a ∧ b+2*c+3*d ≤ w ∧
    i+k ≤ m ∧ r = b+i-A := by
  unfold levelQ
  omega
end FS16Aster71.Bevel.Tilt
end

noncomputable section
namespace FS16Aster71.Bevel.Tilt
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 Finset Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a w z p R m i b c d B C D L l k q t δ v r A F : ℕ}

abbrev Layer := Σ _u : Triple, Σ _v : ℕ,ℕ
def high (w : ℕ) (u : Token) :=
  0 < levelQ w (u.1 0) (u.1 1) (u.1 2) (u.1 3) (u.2+1)
def bands (w z p R m : ℕ) : Finset Layer :=
  (dropped w z p R).sigma fun ⟨B,C,D⟩ =>
    (Icc 1 (C+D)).sigma fun v => range (slots m w z B C D v)
def walk (w z i b c d k : ℕ) : Layer :=
  let q := levelQ w i b c d k
  let t := depthT z c d q
  let δ := min (z-d) (q/2)-t
  ⟨(w-(2*c+3*d)+t-k,c+q-t-2*δ,d+δ),q-δ,b+i-(k-q)⟩
def retrace (w z B C D v r : ℕ) : Token :=
  let δ := v-C
  let q := v+δ
  let t := tooth z C D v
  let c := C+2*δ+t-q
  let d := D-δ
  let k := w-(2*c+3*d)+t-B
  let F := width w c d k q
  ⟨vec (k-q+(r-min r F)) (min r F) c d,k-1⟩

theorem walk_to (h : Rim a w z p R m)
    (hx : (⟨vec i b c d,k⟩ : Token) ∈ vanished a w z p R m)
    (hq : 0 < levelQ w i b c d (k+1)) :
    let y := walk w z i b c d (k+1)
    y ∈ bands w z p R m ∧
      retrace w z y.1.1 y.1.2.1 y.1.2.2 y.2.1 y.2.2 = ⟨vec i b c d,k⟩ := by
  obtain ⟨_,hw,hz,hp,hm,h₁,h₂,h₃,h₄,hy⟩ := vanish_mem.mp hx
  let q := levelQ w i b c d (k+1)
  let t := depthT z c d q
  let δ := min (z-d) (q/2)-t
  let B := w-(2*c+3*d)+t-(k+1)
  let C := c+q-t-2*δ
  let D := d+δ
  let v := q-δ
  let r := b+i-(k+1-q)
  have ht : t = min c (min (z-d) (q/2)) := rfl
  have hj : δ = min (z-d) (q/2)-t := rfl
  obtain ⟨jv,tv,qv,cc,dd,vv,pos⟩ := turn_forward (C:=C) (D:=D) (v:=v) ht hj hz rfl rfl rfl
  obtain ⟨ww,pp,kk⟩ := face_forward (B:=B) hw (by omega : 1 ≤ k+1) rfl h₁ h₂ h₃ h₄ hp ht hj cc rfl rfl
  change R < c+2*d+q-t at hy
  have y : R < C+2*D := by unfold D; omega
  have hd : D = d+δ := rfl
  obtain ⟨_,qk,_,_,_,price⟩ := corner_slot h.room h.broad cc hd y ww kk
    (by omega) (by omega) qv rfl rfl
  obtain ⟨sr,br,ir⟩ := corner_width (r:=r) hw hm (show q = _ from rfl) qk hq rfl rfl rfl
  change (⟨(B,C,D),v,r⟩ : Layer) ∈ bands w z p R m ∧ retrace w z B C D v r = _
  constructor
  · rw [bands,mem_sigma,mem_drop]
    refine ⟨⟨ww,dd,pp,y⟩,?_⟩
    change (⟨v,r⟩ : Σ _ : ℕ,ℕ) ∈ (Icc 1 (C+D)).sigma _
    rw [mem_sigma,mem_Icc,mem_range,slots,←tv]
    dsimp only
    exact ⟨⟨pos hq,vv⟩,by omega⟩
  have ci : C+2*δ+t-q=c := by omega
  have di : D-δ=d := by omega
  have ki : w-(2*c+3*d)+t-B=k+1 := by omega
  unfold retrace
  dsimp only
  rw [←jv,←qv,←tv,ci,di,ki,←ir,←br,Nat.add_sub_cancel]
end FS16Aster71.Bevel.Tilt
end

noncomputable section
namespace FS16Aster71.Bevel.Tilt
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 Finset Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a w z p R m i b c d B C D L l k q t δ v r A F : ℕ}

theorem trace_to (h : Rim a w z p R m)
    (hx : (⟨(B,C,D),v,r⟩ : Layer) ∈ bands w z p R m) :
    let u := retrace w z B C D v r
    u ∈ (vanished a w z p R m).filter (high w) ∧
      walk w z (u.1 0) (u.1 1) (u.1 2) (u.1 3) (u.2+1) = ⟨(B,C,D),v,r⟩ := by
  simp only [bands,mem_sigma,mem_drop,mem_Icc,mem_range] at hx
  obtain ⟨⟨hw,hz,hp,hy⟩,⟨vp,vn⟩,hr⟩ := hx
  let δ := v-C
  let q := v+δ
  let t := tooth z C D v
  let c := C+2*δ+t-q
  let d := D-δ
  let k := w-(2*c+3*d)+t-B
  let F := width w c d k q
  let b := min r F
  let i := k-q+(r-b)
  have qv : q = v+δ := rfl
  have qp : 1 ≤ q := by omega
  obtain ⟨ht,hj,hc,hd,hz'⟩ := turn_back (t:=t) (δ:=δ) (c:=c) (d:=d) rfl rfl hz vn rfl rfl
  obtain ⟨_,pp,kk,ke,h₁,h₂,h₃,h₄⟩ := face_back (k:=k) hw hp ht hj hc hd rfl qp
  obtain ⟨ww,qk,hk,hf,hg,price⟩ := corner_slot (F:=F) h.room h.broad hc hd hy hw ke
    (by omega) (by omega) qv rfl rfl
  have bound : r ≤ F+m-k-(k-q) := by
    unfold slots at hr
    change m+1+3*B+min t B-(2*(w-(2*C+3*D))+2*v) > r at hr
    omega
  obtain ⟨eq,ha,wb,hm,ri⟩ := recover_slot (b:=b) (i:=i) ww qk hk hf rfl hg bound rfl rfl
  change (⟨vec i b c d,k-1⟩ : Token) ∈ (vanished a w z p R m).filter (high w) ∧
    walk w z i b c d (k-1+1) = _
  rw [mem_filter,vanish_mem]
  change (_ ∧ 0 < levelQ w i b c d (k-1+1)) ∧ _
  rw [Nat.sub_add_cancel kk,←eq]
  constructor
  · exact ⟨⟨ha,wb,hz',pp,hm,h₁,h₂,h₃,h₄,by
      rw [show depthT z c d (v+δ) = t from ht.symm]
      omega⟩,qp⟩
  have tv : depthT z c d q = t := ht.symm
  have jv : min (z-d) (q/2)-t = δ := hj.symm
  have vq : q-δ=v := by omega
  have ci : c+q-t-2*δ=C := by omega
  have bi : w-(2*c+3*d)+t-k=B := by omega
  unfold walk
  dsimp only
  rw [←eq,tv,jv,vq,ci,bi,←hd,←ri]

theorem high_card (h : Rim a w z p R m) :
    #((vanished a w z p R m).filter (high w)) = #(bands w z p R m) := by
  refine card_bij' (fun u _ => walk w z (u.1 0) (u.1 1) (u.1 2) (u.1 3) (u.2+1))
    (fun y _ => retrace w z y.1.1 y.1.2.1 y.1.2.2 y.2.1 y.2.2) ?_ ?_ ?_ ?_
  · rintro ⟨x,k⟩ hu
    obtain ⟨hx,hq⟩ := mem_filter.mp hu
    exact (walk_to h (by rw [vec_id];exact hx) hq).1
  · rintro ⟨⟨B,C,D⟩,v,r⟩ hy
    exact (trace_to h hy).1
  · rintro ⟨x,k⟩ hu
    obtain ⟨hx,hq⟩ := mem_filter.mp hu
    have he := (walk_to (i:=x 0) (b:=x 1) (c:=x 2) (d:=x 3) (k:=k)
      h (by rw [vec_id];exact hx) hq).2
    rw [vec_id] at he
    exact he
  · rintro ⟨⟨B,C,D⟩,v,r⟩ hy
    exact (trace_to h hy).2
end FS16Aster71.Bevel.Tilt
end

noncomputable section
namespace FS16Aster71.Bevel.Tilt
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 Finset Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a w z p R m i b c d B C D L l k q t δ v r A F : ℕ}

def lowerBands (w z p R m : ℕ) : Finset Layer :=
  (dropped w z p R).sigma fun x =>
    (range x.1).sigma fun k => Icc (k+1) (m-(k+1))

theorem low_card (h : Rim a w z p R m) :
    #((vanished a w z p R m).filter (fun u => ¬high w u)) = #(lowerBands w z p R m) := by
  have ha := h.room
  refine card_bij' (fun u _ => ⟨(w-(u.1 1+2*u.1 2+3*u.1 3),u.1 2,u.1 3),u.2,u.1 0⟩)
    (fun y _ => ⟨vec y.2.2 (w-(y.1.1+2*y.1.2.1+3*y.1.2.2)) y.1.2.1 y.1.2.2,y.2.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨x,k⟩ hu
    obtain ⟨hx,hq⟩ := mem_filter.mp hu
    obtain ⟨_,hw,hz,hp,hm,_,_,_,_,hy⟩ := vanish_mem.mp
      (show (⟨vec (x 0) (x 1) (x 2) (x 3),k⟩ : Token) ∈ vanished a w z p R m by
        rw [vec_id];exact hx)
    change ¬ 0 < levelQ w (x 0) (x 1) (x 2) (x 3) (k+1) at hq
    simp only [lowerBands,mem_sigma,mem_range,mem_Icc,mem_drop]
    unfold depthT levelQ at *
    omega
  · rintro ⟨⟨B,C,D⟩,k,i⟩ hy
    simp only [lowerBands,mem_sigma,mem_range,mem_Icc,mem_drop] at hy
    have he : levelQ w i (w-(B+2*C+3*D)) C D (k+1) = 0 := by unfold levelQ;omega
    rw [mem_filter,vanish_mem]
    change (_ ∧ ¬0 < levelQ w i (w-(B+2*C+3*D)) C D (k+1))
    rw [he]
    simp only [depthT]
    omega
  · rintro ⟨x,k⟩ hu
    obtain ⟨hx,_⟩ := mem_filter.mp hu
    have hw := (Hinge.inside.mp (mem_sigma.mp hx).1).2.1
    rw [ord_eq] at hw
    dsimp only at hw
    change (⟨vec (x 0) (w-(w-(x 1+2*x 2+3*x 3)+2*x 2+3*x 3)) (x 2) (x 3),k⟩ : Token) = _
    rw [show w-(w-(x 1+2*x 2+3*x 3)+2*x 2+3*x 3)=x 1 by omega,vec_id]
  · rintro ⟨⟨B,C,D⟩,k,i⟩ hy
    simp only [lowerBands,mem_sigma,mem_range,mem_Icc,mem_drop] at hy
    change (⟨(w-(w-(B+2*C+3*D)+2*C+3*D),C,D),k,i⟩ : Layer) = _
    rw [show w-(w-(B+2*C+3*D)+2*C+3*D)=B by omega]
end FS16Aster71.Bevel.Tilt
end

noncomputable section
namespace FS16Aster71.Bevel.Tilt
open FS16Aster71.Contact Koala73.Geometry.FS16Halyard71 Finset Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a w z p R m i b c d B C D L l k q t δ v r A F : ℕ}
def forgotten (a w z p R : ℕ) := (Hinge.pool a w z p).filter fun x => R < x 2+2*x 3

theorem base (h : Rim a w z p R m) :
    (∑ x ∈ forgotten a w z p R,(m-x 0)) = #(dropped w z p R) * Hinge.tri m := by
  let s := (dropped w z p R).sigma fun y => range (a+1-(y.1+y.2.1+y.2.2))
  have e : (∑ x ∈ forgotten a w z p R,(m-x 0)) = ∑ y ∈ s,(m-y.2) := by
    refine sum_bij' (fun x _ => ⟨(x 1,x 2,x 3),x 0⟩)
      (fun y _ => vec y.2 y.1.1 y.1.2.1 y.1.2.2) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [forgotten,mem_filter,Hinge.inside,deg_eq,ord_eq] at hx
      simp only [s,mem_sigma,mem_range,mem_drop]
      omega
    · rintro ⟨⟨b,c,d⟩,i⟩ hy
      simp only [s,mem_sigma,mem_range,mem_drop] at hy
      rw [forgotten,mem_filter,Hinge.inside,ord_eq,deg_eq]
      change (i+b+c+d ≤ a ∧ b+2*c+3*d ≤ w ∧ d ≤ z ∧ c+d ≤ p) ∧ R < c+2*d
      omega
    · intro x _
      exact vec_id x
    · rintro ⟨⟨b,c,d⟩,i⟩ _
      rfl
    · intro x _
      rfl
  rw [e]
  unfold s
  rw [sum_sigma,←smul_eq_mul,←sum_const]
  refine sum_congr rfl ?_
  rintro ⟨b,c,d⟩ hy
  have hh := h.room
  rw [mem_drop] at hy
  rw [Hinge.tri_eq,Hinge.triangle]
  symm
  exact sum_subset (range_mono (by dsimp only;omega)) fun i _ hi => by rw [mem_range] at hi;omega

theorem per_point (x : Shape) :
    Hinge.charge w z p m x + #(Ico (useNew w z p R m x) (useOld w z p m x)) =
    (if x 2+2*x 3 ≤ R then released w z p R m x else 0) +
    (if R < x 2+2*x 3 then m-x 0 else 0) := by
  rw [Nat.card_Ico,Hinge.charge,Tickets.Joint.fee,Tickets.Joint.saved,useNew,useOld,
    released,Tickets.Fourth.fee,Tickets.Fourth.saved,Tickets.Fourth.capGain]
  generalize Tickets.pairedGain (x 0) (x 1) (x 2) (w-(x 1+2*x 2+3*x 3)) (z-x 3) (p-(x 2+x 3)) = u
  let g := min (2*(R-(x 2+2*x 3))) ((R-(x 2+2*x 3))+min (z-x 3) (x 2))
  generalize min (x 0+g) (min ((w-(x 1+2*x 2+3*x 3))+g) ((w-(x 1+2*x 2+3*x 3))+(x 1+g)/2)) = v
  split <;> split <;> omega

theorem delta (h : Rim a w z p R m) :
    Hinge.bill a w z p m + #(vanished a w z p R m) =
    flat a w z p R m + #(dropped w z p R)*Hinge.tri m := by
  rw [Hinge.bill_eq h.third,vanished,card_sigma,←sum_add_distrib,←base h,flat,physical,
    forgotten,sum_filter,sum_filter,←sum_add_distrib]
  exact sum_congr rfl fun x _ => per_point x
end FS16Aster71.Bevel.Tilt
end

noncomputable section
namespace FS16Aster71.Bevel.Tilt
open Finset
variable {a w z p R m i b c d B C D L l k q t δ v r A F : ℕ}

theorem ladder (h : 2*b ≤ m) :
    ∑ i ∈ range b,(m+1-2*(i+1)) = b*(m-b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ,ih (by omega)]
    zify [show b ≤ m by omega,show b+1 ≤ m by omega,show 2*(b+1) ≤ m+1 by omega]
    ring

theorem ladder' (h : 2*b ≤ m) :
    ∑ i ∈ Icc 1 b,(m+1-2*i) = b*(m-b) := by
  have he : Icc 1 b = Ico 1 (b+1) := by ext x;simp only [mem_Icc,mem_Ico];omega
  rw [he,sum_Ico_eq_sum_range,Nat.add_sub_cancel,←ladder h]
  exact sum_congr rfl fun i _ => by rw [add_comm 1 i]

def plus (z b c d : ℕ) := ∑ v ∈ Icc 1 (c+d),min (tooth z c d v) b

theorem levels (h : Rim a w z p R m) (hb : (b,c,d) ∈ dropped w z p R) :
    (∑ v ∈ Icc 1 (c+d), slots m w z b c d v) =
      (c+d)*(m+3*b-2*(w-(2*c+3*d))-(c+d)) + plus z b c d := by
  have hh := h.broad
  rw [mem_drop] at hb
  have hl : 2*(c+d) ≤ m+3*b-2*(w-(2*c+3*d)) := by omega
  rw [←ladder' hl,plus,←sum_add_distrib]
  refine sum_congr rfl fun v hv => ?_
  rw [mem_Icc] at hv
  unfold slots
  omega

theorem lows (h : Rim a w z p R m) (hb : (b,c,d) ∈ dropped w z p R) :
    (∑ k ∈ range b,#(Icc (k+1) (m-(k+1)))) = b*(m-b) := by
  have hh := h.broad
  rw [mem_drop] at hb
  rw [←ladder (by omega : 2*b ≤ m)]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [Nat.card_Icc]
  omega

def excessIndex (R c d : ℕ) := c+2*d-(R+1)

def extra (w z p R : ℕ) : Finset Layer := (dropped w z p R).sigma fun ⟨b,c,d⟩ =>
  (Icc 1 (c+d)).sigma fun v => Icc 1 (min (tooth z c d v) b)
def moved (w z p R : ℕ) : Finset Layer := (dropped w z p R).sigma fun ⟨_,c,d⟩ =>
  (Icc 1 (excessIndex R c d)).sigma fun r => Icc (2*r) (c+d)

theorem extra_card (h : Rim a w z p R m) :
    #(extra w z p R) = #(moved w z p R) := by
  have h₁ := h.first
  have h₂ := h.second
  refine card_bij'
    (fun y _ => ⟨(y.1.1-y.2.2,y.1.2.1-y.2.2,y.1.2.2+y.2.2),y.2.2,y.2.1⟩)
    (fun y _ => ⟨(y.1.1+y.2.1,y.1.2.1+y.2.1,y.1.2.2-y.2.1),y.2.2,y.2.1⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨⟨b,c,d⟩,v,r⟩ hy
    simp only [extra,moved,mem_sigma,mem_Icc,mem_drop,tooth,excessIndex] at hy ⊢
    omega
  · rintro ⟨⟨b,c,d⟩,r,v⟩ hy
    simp only [extra,moved,mem_sigma,mem_Icc,mem_drop,tooth,excessIndex] at hy ⊢
    omega
  · rintro ⟨⟨b,c,d⟩,v,r⟩ hy
    simp only [extra,mem_sigma,mem_Icc,mem_drop,tooth] at hy
    change (⟨(b-r+r,c-r+r,d+r-r),v,r⟩ : Layer) = _
    rw [Nat.sub_add_cancel (by omega : r ≤ b),Nat.sub_add_cancel (by omega : r ≤ c),
      Nat.add_sub_cancel]
  · rintro ⟨⟨b,c,d⟩,r,v⟩ hy
    simp only [moved,mem_sigma,mem_Icc,mem_drop,excessIndex] at hy
    change (⟨(b+r-r,c+r-r,d-r+r),r,v⟩ : Layer) = _
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.sub_add_cancel (by omega : r ≤ d)]

theorem plus_sum (h : Rim a w z p R m) :
    (∑ y ∈ dropped w z p R,plus z y.1 y.2.1 y.2.2) =
    ∑ y ∈ dropped w z p R,excessIndex R y.2.1 y.2.2 * ((y.2.1+y.2.2)-excessIndex R y.2.1 y.2.2) := by
  have h₁ := h.first
  have h₂ := h.second
  trans #(extra w z p R)
  · rw [extra,card_sigma]
    refine sum_congr rfl ?_
    rintro ⟨b,c,d⟩ hy
    simp only [card_sigma,Nat.card_Icc,Nat.add_sub_cancel,plus]
  rw [extra_card h,moved,card_sigma]
  refine sum_congr rfl ?_
  rintro ⟨b,c,d⟩ hy
  rw [mem_drop] at hy
  simp only [card_sigma,Nat.card_Icc]
  exact ladder' (by unfold excessIndex;omega)
end FS16Aster71.Bevel.Tilt
end

noncomputable section
namespace FS16Aster71.Bevel.Tilt
open Finset
open scoped Classical
variable {a w z p R m i b c d B C D L l k q t δ v r A F : ℕ}

def countAt (w R m b c d : ℕ) :=
  (c+d)*(m+3*b-2*(w-(2*c+3*d))-(c+d)) +
  excessIndex R c d * (c+d-excessIndex R c d) + b*(m-b)

theorem vanished_eq (h : Rim a w z p R m) :
    #(vanished a w z p R m) =
      ∑ y ∈ dropped w z p R,countAt w R m y.1 y.2.1 y.2.2 := by
  rw [←card_filter_add_card_filter_not (high w),high_card h,low_card h,bands,lowerBands,
    card_sigma,card_sigma]
  simp only [countAt,sum_add_distrib]
  rw [←plus_sum h]
  congr 1
  · rw [←sum_add_distrib]
    refine sum_congr rfl ?_
    rintro ⟨b,c,d⟩ hy
    simp only [card_sigma,card_range]
    exact levels h hy
  refine sum_congr rfl ?_
  rintro ⟨b,c,d⟩ hy
  rw [card_sigma]
  exact lows h hy

def flipWeight (b c d : ℕ) : ℤ := 4*((c:ℤ)+d)*b
def flip (w : ℕ) (y : Triple) : Triple := (w-(y.1+2*y.2.1+3*y.2.2),y.2)

theorem reflected (w z p R : ℕ) :
    (∑ y ∈ dropped w z p R,flipWeight (flip w y).1 y.2.1 y.2.2) =
    ∑ y ∈ dropped w z p R,flipWeight y.1 y.2.1 y.2.2 := by
  have hf (y : Triple) (hy : y ∈ dropped w z p R) : flip w y ∈ dropped w z p R := by
    rcases y with ⟨b,c,d⟩
    simp only [flip,mem_drop,Prod.mk.injEq] at hy ⊢
    omega
  have hinv (y : Triple) (hy : y ∈ dropped w z p R) : flip w (flip w y) = y := by
    rcases y with ⟨b,c,d⟩
    rw [mem_drop] at hy
    change (w-(w-(b+2*c+3*d)+2*c+3*d),c,d) = _
    rw [show w-(w-(b+2*c+3*d)+2*c+3*d)=b by omega]
  exact sum_bij' (fun y _ => flip w y) (fun y _ => flip w y) hf hf hinv hinv (fun _ _ => rfl)

def lostPrice (m R b c d : ℕ) :=
  credit2 m (R+1-d:ℕ) (excessIndex R c d) b

theorem balance_at (h : Rim a w z p R m) (hy : (b,c,d) ∈ dropped w z p R) :
    2*(countAt w R m b c d:ℤ)+lostPrice m R b c d+flipWeight (w-(b+2*c+3*d)) c d =
      2*(Hinge.tri m:ℤ)+flipWeight b c d := by
  have h₁ := h.first
  have h₂ := h.second
  have h₃ := h.broad
  rw [mem_drop] at hy
  have he : 2*(Hinge.tri m:ℤ) = (m:ℤ)*(m+1) := by
    rw [Hinge.tri_eq]
    exact_mod_cast Hinge.triangle_twice m
  rw [he]
  unfold countAt lostPrice flipWeight credit2 excessIndex
  push_cast [Nat.cast_sub (by omega : b ≤ m),Nat.cast_sub (by omega : d ≤ R+1),
    Nat.cast_sub (by omega : 2*c+3*d ≤ w),Nat.cast_sub (by omega : b+2*c+3*d ≤ w),
    Nat.cast_sub (by omega : R+1 ≤ c+2*d),Nat.cast_sub (by omega : c+2*d-(R+1) ≤ c+d),
    Nat.cast_sub (by omega : 2*(w-(2*c+3*d)) ≤ m+3*b),
    Nat.cast_sub (by omega : c+d ≤ m+3*b-2*(w-(2*c+3*d)))]
  ring

theorem balance (h : Rim a w z p R m) :
    2*(#(vanished a w z p R m):ℤ) +
      (∑ y ∈ dropped w z p R,lostPrice m R y.1 y.2.1 y.2.2) =
    2*((#(dropped w z p R)*Hinge.tri m:ℕ):ℤ) := by
  apply add_right_cancel (b:=(∑ y ∈ dropped w z p R,flipWeight y.1 y.2.1 y.2.2))
  rw [vanished_eq h,Nat.cast_sum,mul_sum,←sum_add_distrib]
  conv_lhs => rw [←reflected]
  rw [←sum_add_distrib]
  have he : 2*((#(dropped w z p R)*Hinge.tri m:ℕ):ℤ) =
      ∑ _y ∈ dropped w z p R,2*(Hinge.tri m:ℤ) := by
    rw [sum_const,nsmul_eq_mul,Nat.cast_mul]
    ring
  rw [he,←sum_add_distrib]
  refine sum_congr rfl ?_
  rintro ⟨b,c,d⟩ hy
  exact balance_at h hy
end FS16Aster71.Bevel.Tilt
end

noncomputable section
namespace FS16Aster71.Bevel.Tilt
open Finset
open scoped Classical
variable {a w z p R m i b c d B C D L l k q t δ v r A F : ℕ}

abbrev RootIndex := Σ _j : ℕ,Σ _i : ℕ,ℕ
def corner (B H : ℕ) : Finset RootIndex :=
  (range (min B H+1)).sigma fun j =>
    (range (min ((B-j)/2) (H-j)+1)).sigma fun i => range ((B-j)-2*i+1)

theorem reindex (h : Rim a w z p R m) :
    (∑ y ∈ dropped w z p R,lostPrice m R y.1 y.2.1 y.2.2) = rebate2 w z p R m := by
  let B := w+z-(2*R+2)
  let H := p+z-(R+1)
  have h₁ := h.first
  have h₂ := h.second
  have h₃ := h.top
  have h₄ := h.side
  trans ∑ y ∈ corner B H,credit2 m (R+1-z+y.1:ℕ) y.2.1 y.2.2
  · refine sum_bij'
      (fun x _ => ⟨z-x.2.2,excessIndex R x.2.1 x.2.2,x.1⟩)
      (fun y _ => (y.2.2,R+1+y.2.1-2*(z-y.1),z-y.1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨b,c,d⟩ hy
      simp only [corner,mem_drop,mem_sigma,mem_range,excessIndex,B,H] at hy ⊢
      omega
    · rintro ⟨j,i,b⟩ hy
      simp only [corner,mem_drop,mem_sigma,mem_range,B,H] at hy ⊢
      omega
    · rintro ⟨b,c,d⟩ hy
      rw [mem_drop] at hy
      change (b,R+1+excessIndex R c d-2*(z-(z-d)),z-(z-d)) = _
      rw [show z-(z-d)=d by omega,show R+1+excessIndex R c d-2*d=c by unfold excessIndex;omega]
    · rintro ⟨j,i,b⟩ hy
      simp only [corner,mem_sigma,mem_range,B,H] at hy
      change (⟨z-(z-j),excessIndex R (R+1+i-2*(z-j)) (z-j),b⟩ : RootIndex) = _
      rw [show z-(z-j)=j by omega,show excessIndex R (R+1+i-2*(z-j)) (z-j)=i by unfold excessIndex;omega]
    · rintro ⟨b,c,d⟩ hy
      rw [mem_drop] at hy
      change credit2 m (R+1-d:ℕ) (excessIndex R c d) b = credit2 m (R+1-z+(z-d):ℕ) _ _
      rw [show R+1-z+(z-d)=R+1-d by omega]
  simp only [corner,sum_sigma,rebate2,loss2,plane2,B,H]

theorem rebate (h : Rim a w z p R m) (n : packed36 w z p R m = 36*(C:ℤ)) :
    cut a w z p R m C := by
  have h₁ := balance h
  rw [reindex h] at h₁
  rw [packed_eq] at n
  have h₂ := delta h
  unfold cut
  omega
end FS16Aster71.Bevel.Tilt
end
end
