import ProximityPrize.SubmissionLower.TiltCost7113
set_option Elab.async false
set_option linter.all false

section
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
namespace Aster71.Bevel.Tilt
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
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
end Aster71.Bevel.Tilt
end

noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom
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
end Aster71.Bevel.Tilt
end

noncomputable section
namespace Aster71.Bevel.Tilt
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
end Aster71.Bevel.Tilt
end

noncomputable section
namespace Aster71.Bevel.Tilt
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
end Aster71.Bevel.Tilt
end

noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Contact Koala73.Geometry.Halyard71 Finset Koala73.Geometry Koala73.Loom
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
end Aster71.Bevel.Tilt
end

noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Contact Koala73.Geometry.Halyard71 Finset Koala73.Geometry Koala73.Loom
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
end Aster71.Bevel.Tilt
end

noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Contact Koala73.Geometry.Halyard71 Finset Koala73.Geometry Koala73.Loom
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
end Aster71.Bevel.Tilt
end

noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Contact Koala73.Geometry.Halyard71 Finset Koala73.Geometry Koala73.Loom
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
end Aster71.Bevel.Tilt
end

noncomputable section
namespace Aster71.Bevel.Tilt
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
end Aster71.Bevel.Tilt
end

noncomputable section
namespace Aster71.Bevel.Tilt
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
end Aster71.Bevel.Tilt
end

noncomputable section
namespace Aster71.Bevel.Tilt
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
end Aster71.Bevel.Tilt
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Contact MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
variable {k ι : Type} [Field k]
  {a w m z p R y d n c C N L l : ℕ}

def facetCollect (k : Type) [Field k] (a w z p R L d n : ℕ) :=
  seriesSpace k (tiles a w z p R L) (fun x => n-d*x.degree)

instance facetFinite : Module.Finite k (facetCollect k a w z p R L d n) := space_finite

theorem facetPhysical (hz : z ≤ l) :
    facetCollect k a w z p R L d n ≤ Contact.physical k a w l d n := by
  intro F hF
  apply series_mem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := series_mem.mp hF x hx
  obtain ⟨hd,hw,h₃,_⟩ := tile.mp ha
  exact ⟨Contact.entry.mpr ⟨hd,hw,h₃.trans hz⟩,hb⟩

theorem facetMapped (α β : k) (a w z p R L m d n : ℕ) :
    (facetCollect k a w z p R L d n).map (channel α β m) ≤ targets α a w z p R L m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β m (series_mem.mp hF x hx).1 _

theorem facetEstimate [Fintype ι] (pin msg : ι → k) (hz : z ≤ l)
    (a w p R L m d n : ℕ) :
    volume a w z p R L d n ≤ Fintype.card ι * bill a w z p R L m +
      finrank k (vault pin msg m a w l d n) := by
  rw [show volume a w z p R L d n = finrank k (facetCollect k a w z p R L d n)
    from (series_dim ..).symm]
  refine (simultaneous (P:=fun i => Image (pin i) m) (V:=facetCollect k a w z p R L d n)
    (W:=vault pin msg m a w l d n) (fun i => channel (pin i) (msg i) m)
    (fun _ hF he => mem_vault.mpr
      ⟨facetPhysical hz hF,fun i => channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (facetMapped ..)).trans (targets_bound ..)

theorem facetVolume (ha : w ≤ a) (hl : 2*w ≤ L) (hn : d*a ≤ n)
    (hs : rectangle (massAt a w z p R L d n) (w+1) 256 = N) :
    volume a w z p R L d n = N := by
  rw [mass ha hl hn]
  rwa [rectangle_eq] at hs

theorem facetNoTrim (h : m+w ≤ a+2*z+4) :
    Trim.errorFix a w z m = 0 := by
  have hv : Trim.arg w m a z = 0 := by unfold Trim.arg; omega
  simp [Trim.errorFix,hv,Trim.correction]

theorem facetNoSurplus (h : m+w+y ≤ a+4*z) :
    Bevel.surplus a w z y m = 0 := by
  refine sum_eq_zero ?_
  rintro ⟨i,j,b,r⟩ ht
  rw [mem_pocket] at ht
  change delta34 (height a w i j m - r - 4*(z-b)) = 0
  have h₁ : height a w i j m - r - 4*(z-b) = 0 := by
    unfold height
    omega
  rw [h₁]
  decide

/-- The exact correction is needed because the fourth equation subtracts a bill. -/
theorem facetFee (hg : Guards a w z p R y m) (hr : Rim a w z p R m)
    (ha : Hinge.allowed a w z p m = true)
    (hc : m+w ≤ a+p+1) (ht : m+w ≤ a+2*z+4) (hs : m+w+y ≤ a+4*z)
    (hp : packed36 w z p R m = 36*(C:ℤ))
    (hv : Hinge.value a w z p m = 12*((c+C+fastLine a w y m:ℕ):ℤ)) :
    bill a w z p R (a+w-y) m = c := by
  have h := Hinge.bill_value (Hinge.allowed_scope ha)
  rw [no_tail hc,facetNoTrim ht,hv,fastLine_eq] at h
  have h₁ := balance hr
  rw [reindex hr] at h₁
  rw [packed_eq] at hp
  have h₂ := delta hr
  rw [flat,charge_sum hg,split_gain,facetNoSurplus hs] at h₂
  omega

theorem facetBound [Fintype ι] (pin msg : ι → k) (hi : Fintype.card ι = 262144)
    (hz : z ≤ l) (hb : bill a w z p R L m = c) (hv : volume a w z p R L d n = C)
    (hu : 262144*c+N ≤ C) :
    N ≤ finrank k (vault pin msg m a w l d n) := by
  have h := facetEstimate pin msg hz a w p R L m d n
  rw [hi,hb,hv] at h
  omega

end Aster71.Bevel.Tilt
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Tickets.Fourth
variable {a b c s e f v E G V : ℕ}
def coinCount (e f c v : ℕ) :=
  min (f+min e f) (min (2*v) (v+min e c))
def earned (a b s t : ℕ) :=
  min (a+t) (min (s+t) (s+(b+t)/2))
private theorem minStep {i j k l : ℕ} (ha : i ≤ k) (hb : j ≤ l) :
    min i j ≤ min k l := by omega
theorem gainIncrease (h : e ≤ E) (a b c s : ℕ) :
    gain a b c s e ≤ gain a b c s E := by
  unfold gain limit
  exact minStep (minStep (by omega) (by omega))
    (minStep (minStep (minStep (by omega) (by omega)) (minStep (by omega) (by omega)))
      (minStep (by omega) (by omega)))
theorem paidIncrease (h : e ≤ E) (a b s : ℕ) :
    earned a b s e ≤ earned a b s E := by
  unfold earned
  exact minStep (by omega) (minStep (by omega) (by omega))
theorem paidMeet (a b s i j : ℕ) : earned a b s (min i j) = min (earned a b s i) (earned a b s j) := by
  rcases Nat.le_total i j with h|h
  · rw [Nat.min_eq_left h,Nat.min_eq_left (paidIncrease h a b s)]
  · rw [Nat.min_eq_right h,Nat.min_eq_right (paidIncrease h a b s)]
theorem capDisplay (a b c s e f v : ℕ) :
    capGain a b c s e f v =
    min (gain a b c s (min e f)) (earned a b s (coinCount e f c v)) := by
  have h₁ (r : ℕ) : min (min (a+f+r) (s+f+r)) ((2*s+b+f+r)/2) =
      earned a b s (f+r) := by
    unfold earned
    rw [Nat.min_assoc, Nat.add_assoc a, Nat.add_assoc s]
    rw [show (2*s+b+f+r)/2=s+(b+(f+r))/2 by omega]
  unfold capGain pairedGain coinCount
  dsimp only
  rw [h₁,Nat.min_assoc,paidMeet]
  rfl
theorem coinMeet (he : e ≤ E) (hf : f ≤ G) (hv : v ≤ V) (ht : v+c ≤ 2*e+1) :
    coinCount e f c v = min (coinCount e G c v) (coinCount E f c V) := by
  unfold coinCount
  omega
theorem capMeet (he : e ≤ E) (hf : f ≤ G) (hv : v ≤ V) (ht : v+c ≤ 2*e+1) (a b s : ℕ) :
    capGain a b c s e f v = min (capGain a b c s e G v) (capGain a b c s E f V) := by
  rw [capDisplay,capDisplay,capDisplay]
  have h₁ : gain a b c s (min e f) = min (gain a b c s (min e G)) (gain a b c s (min E f)) := by
    have h₂ := gainIncrease (show min e f ≤ min e G by omega) a b c s
    have h₃ := gainIncrease (show min e f ≤ min E f by omega) a b c s
    rcases (show min e f = min e G ∨ min e f = min E f by omega) with h|h
    · rw [h] at h₃ ⊢
      exact (Nat.min_eq_left h₃).symm
    · rw [h] at h₂ ⊢
      exact (Nat.min_eq_right h₂).symm
  rw [h₁,coinMeet he hf hv ht,paidMeet]
  omega
end Aster71.Tickets.Fourth

noncomputable section
namespace Aster71.Bevel.Tilt.Mix
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise

structure Cuts where
  z : ℕ
  zBound : ℕ
  p : ℕ
  P : ℕ
  r : ℕ
  R : ℕ
  hz : z ≤ zBound
  hp : p ≤ P
  hr : r ≤ R
  hc : r ≤ 2*z+1

def first (cutFrame : Cuts) (c d : ℕ) := d ≤ cutFrame.z ∧ c+2*d ≤ cutFrame.r
def second (cutFrame : Cuts) (c d : ℕ) := c+d ≤ cutFrame.p
def pass (cutFrame : Cuts) (c d : ℕ) :=
  d ≤ cutFrame.zBound ∧ c+d ≤ cutFrame.P ∧ c+2*d ≤ cutFrame.R ∧ (first cutFrame c d ∨ second cutFrame c d)
def fee (w : ℕ) (cutFrame : Cuts) (m a b c d : ℕ) :=
  let A := Tickets.Fourth.fee w cutFrame.z cutFrame.P cutFrame.r m a b c d
  let B := Tickets.Fourth.fee w cutFrame.zBound cutFrame.p cutFrame.R m a b c d
  if first cutFrame c d then if second cutFrame c d then min A B else A else B

variable {a b c d w m h i j l n p q r : ℕ} {cutFrame : Cuts}

theorem winner (hp : pass cutFrame c d) (w m a b : ℕ) :
    ∃ z p r, d ≤ z ∧ c+d ≤ p ∧ c+2*d ≤ r ∧
      fee w cutFrame m a b c d = Tickets.Fourth.fee w z p r m a b c d ∧
      ∀ c' d', d' ≤ z → c'+d' ≤ p → c'+2*d' ≤ r → pass cutFrame c' d' := by
  have ha : ∀ c' d', d' ≤ cutFrame.z → c'+d' ≤ cutFrame.P → c'+2*d' ≤ cutFrame.r → pass cutFrame c' d' :=
    fun _ _ hd hc hr => ⟨Nat.le_trans hd cutFrame.hz,hc,Nat.le_trans hr cutFrame.hr,Or.inl ⟨hd,hr⟩⟩
  have hb : ∀ c' d', d' ≤ cutFrame.zBound → c'+d' ≤ cutFrame.p → c'+2*d' ≤ cutFrame.R → pass cutFrame c' d' :=
    fun _ _ hd hc hr => ⟨hd,Nat.le_trans hc cutFrame.hp,hr,Or.inr hc⟩
  obtain ⟨hd,hp,hr,h⟩ := hp
  by_cases hf : first cutFrame c d
  · by_cases hs : second cutFrame c d
    · rcases min_choice (Tickets.Fourth.fee w cutFrame.z cutFrame.P cutFrame.r m a b c d)
          (Tickets.Fourth.fee w cutFrame.zBound cutFrame.p cutFrame.R m a b c d) with he|he
      · exact ⟨cutFrame.z,cutFrame.P,cutFrame.r,hf.1,hp,hf.2,by simp only [fee,ite_eq_left hf,ite_eq_left hs,he],ha⟩
      · exact ⟨cutFrame.zBound,cutFrame.p,cutFrame.R,hd,hs,hr,by simp only [fee,ite_eq_left hf,ite_eq_left hs,he],hb⟩
    · exact ⟨cutFrame.z,cutFrame.P,cutFrame.r,hf.1,hp,hf.2,by simp only [fee,ite_eq_left hf,ite_eq_right hs],ha⟩
  exact ⟨cutFrame.zBound,cutFrame.p,cutFrame.R,hd,h.resolve_left hf,hr,by simp only [fee,ite_eq_right hf],hb⟩

theorem reduce {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {J : Jet R} {S : Submodule K R} (hp : J.Hit)
    (hz : ∀ v, J.t^m ∣ v → v ∈ S)
    (hs : ∀ h a b c d, b+2*c+3*d ≤ w → pass cutFrame c d → h < fee w cutFrame m a b c d →
      J.raw h a b c d ∈ S)
    (hw : b+2*c+3*d ≤ w) (hc : pass cutFrame c d) : J.raw h a b c d ∈ S := by
  suffices ∀ i j h a b c d, b+2*c+3*d ≤ w → pass cutFrame c d → w-(b+2*c+3*d)< i → w-(c+2*d)<j →
      J.raw h a b c d ∈ S from this (w+1) (w+1) _ _ _ _ _ hw hc (by omega) (by omega)
  intro i
  induction i with
  | zero => intros;omega
  | succ i ih =>
    intro j
    induction j with
    | zero => intros;omega
    | succ j jh =>
      intro h a b c d h₁ h₂ h₃ h₄
      by_cases hh : h < fee w cutFrame m a b c d
      · exact hs _ _ _ _ _ h₁ h₂ hh
      obtain ⟨z,p,r,hd,hct,hcp,he,hn⟩ := winner h₂ w m a b
      rw [he] at hh
      apply Tickets.Fourth.exchange hp h₁ hd hct hcp (le_of_not_gt hh) hz
      intro h' a' b' c' d' h₅ h₆ h₇ h₈ hct2 hcp2
      have hu := hn c' d' h₈ hct2 hcp2
      by_cases h₉ : b+2*c+3*d = b'+2*c'+3*d'
      · exact jh _ _ _ _ _ h₆ hu (by omega) (by omega)
      exact ih (w+1) _ _ _ _ _ h₆ hu (by omega) (by omega)

def tiles (n w : ℕ) (cutFrame : Cuts) (L : ℕ) :=
  (Tilt.tiles n w cutFrame.zBound cutFrame.P cutFrame.R L).filter fun x => first cutFrame (x 2) (x 3) ∨ second cutFrame (x 2) (x 3)
theorem tile {x : Shape} {L : ℕ} : x ∈ tiles n w cutFrame L ↔
    x.degree ≤ n ∧ ord x ≤ w ∧ pass cutFrame (x 2) (x 3) ∧ x.degree+(x 1+x 2+x 3) ≤ L := by
  rw [tiles,mem_filter,Tilt.tile,pass]
  tauto

local notation "Coord" => Fin 4

variable {k : Type} [Field k] {L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



def charge (w : ℕ) (cutFrame : Cuts) (L m : ℕ) (x : Shape) :=
  let i := offset L x.degree
  fee w cutFrame (m-i) (x 0-i) (x 1) (x 2) (x 3)

def bill (n w : ℕ) (cutFrame : Cuts) (L m : ℕ) := ∑ x ∈ tiles n w cutFrame L,charge w cutFrame L m x
def keys (n w : ℕ) (cutFrame : Cuts) (L m : ℕ) := (tiles n w cutFrame L).sigma (fun x => range (charge w cutFrame L m x))
theorem keys_card (m : ℕ) : (keys n w cutFrame L m).card = bill n w cutFrame L m := by
  simp [keys,card_sigma,bill]

def targets (α : k) (n w : ℕ) (cutFrame : Cuts) (L m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(keys n w cutFrame L m) => col α m j.val.1 j.val.2)

instance finite_targets : Module.Finite k (targets α n w cutFrame L m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem targets_bound (α : k) (m : ℕ) :
    finrank k (targets α n w cutFrame L m) ≤ bill n w cutFrame L m := by
  rw [targets,←keys_card,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem key_mem (hx : x ∈ tiles n w cutFrame L) (hi : i < charge w cutFrame L m x) (α : k) :
    col α m x i ∈ targets α n w cutFrame L m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hc : pass cutFrame c d) (htop : a+b+c+d+(b+c+d) ≤ L) : project α m ((unitJet α).raw h a b c d) ∈ targets α n w cutFrame L m := by

  let q := a+b+c+d
  let i := offset L q
  have hi : i ≤ a := by
    unfold i offset q
    omega
  let J := unitJet α
  let U := (targets α n w cutFrame L m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  let coveredSubspace := V.comap (LinearMap.mulLeft k (J.u^i))
  have raw (h a b c d : ℕ) : J.u^i * J.raw h a b c d = J.raw h (i+a) b c d := by
    simp only [Jet.raw,pow_add]
    ring
  have hz : ∀ v, J.t^(m-i) ∣ v → v ∈ coveredSubspace := by
    intro v hv
    change project α m (homogeneousComponent q (J.u^i * v)) ∈ targets α n w cutFrame L m
    have hh : project α m (homogeneousComponent q (J.u^i * v)) = 0 := by
      rw [project_zero]
      have hh : J.t^m ∣ J.u^i * v := by
        refine (pow_dvd_pow _ (show m ≤ i+(m-i) by omega)).trans ?_
        rw [pow_add]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
      change lineX α^m ∣ _ at hh
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
      intro x
      rw [coeff_homogeneousComponent]
      split
      · exact hh x
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs : ∀ h a b c d,b+2*c+3*d ≤ w → pass cutFrame c d →
      h < fee w cutFrame (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hc hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α n w cutFrame L m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : i+a+b+c+d+(b+c+d) ≤ L := by
          have hi' : i = 2*q-L := rfl
          omega
        have hq : q ≤ n := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ n by omega,hw,hc,he'⟩
      rw [charge,deg_eq]
      change h < fee w cutFrame (m-offset L (i+a+b+c+d)) (i+a-offset L (i+a+b+c+d)) b c d
      rw [heq,show offset L q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := reduce (h:=h) (a:=a-i) (contact α) hz hs hw hc
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α n w cutFrame L m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hc : pass cutFrame c d) (htop : a+b+c+d+(b+c+d) ≤ L) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α n w cutFrame L m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hc htop)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial i x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q : Form k) : Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d + α • (Q*(unitJet α).raw h a b c d) := by
      rw [raw_succ,inner_smul,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hc : pass cutFrame c d) (htop : a+b+c+d+(b+c+d) ≤ L) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α n w cutFrame L m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times (L:=L) α 0 m (a:=i) (by omega : i+b+c+d ≤ n) hw hc
    (by omega)
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

theorem mono_tile (α β : k) (m : ℕ) (hx : x ∈ tiles n w cutFrame L) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ targets α n w cutFrame L m := by
  obtain ⟨ha,hw,hc,htop⟩ := tile.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  rw [deg_eq] at htop
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht := shifted_times α β m ha hw hc htop (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring



/-- Pay the fourth cap and the slope on the same monomial. -/
def volume (a w : ℕ) (cutFrame : Cuts) (L d n : ℕ) :=
  ∑ x ∈ tiles a w cutFrame L, (n-d*x.degree)


theorem firstCut (n w : ℕ) (cutFrame : Cuts) (L : ℕ) :
    Tilt.tiles n w cutFrame.z cutFrame.P cutFrame.r L =
    (Tilt.tiles n w cutFrame.zBound cutFrame.P cutFrame.R L).filter fun x => first cutFrame (x 2) (x 3) := by
  ext x
  rw [Tilt.tile,mem_filter,Tilt.tile,first]
  have hz := cutFrame.hz
  have hr := cutFrame.hr
  omega

theorem secondCut (n w : ℕ) (cutFrame : Cuts) (L : ℕ) :
    Tilt.tiles n w cutFrame.zBound cutFrame.p cutFrame.R L =
    (Tilt.tiles n w cutFrame.zBound cutFrame.P cutFrame.R L).filter fun x => second cutFrame (x 2) (x 3) := by
  ext x
  rw [Tilt.tile,mem_filter,Tilt.tile,second]
  have hp := cutFrame.hp
  omega

theorem commonCut (n w : ℕ) (cutFrame : Cuts) (L : ℕ) :
    Tilt.tiles n w cutFrame.z cutFrame.p cutFrame.r L =
    (Tilt.tiles n w cutFrame.zBound cutFrame.P cutFrame.R L).filter fun x => first cutFrame (x 2) (x 3) ∧ second cutFrame (x 2) (x 3) := by
  ext x
  rw [Tilt.tile,mem_filter,Tilt.tile,first,second]
  have hz := cutFrame.hz
  have hr := cutFrame.hr
  have hp := cutFrame.hp
  omega

theorem atomCharge {x : Shape} (hf : first cutFrame (x 2) (x 3)) (hs : second cutFrame (x 2) (x 3))
    (w L m : ℕ) :
    charge w cutFrame L m x + Tilt.charge w cutFrame.z cutFrame.p cutFrame.r L m x =
      Tilt.charge w cutFrame.z cutFrame.P cutFrame.r L m x + Tilt.charge w cutFrame.zBound cutFrame.p cutFrame.R L m x := by
  have hz := cutFrame.hz
  have hp := cutFrame.hp
  have hr := cutFrame.hr
  have hc := cutFrame.hc
  have hd := hf.1
  have hb := hf.2
  have he := Tickets.Fourth.capMeet
    (by omega : cutFrame.z-x 3 ≤ cutFrame.zBound-x 3)
    (by omega : cutFrame.p-(x 2+x 3) ≤ cutFrame.P-(x 2+x 3))
    (by omega : cutFrame.r-(x 2+2*x 3) ≤ cutFrame.R-(x 2+2*x 3))
    (by omega : cutFrame.r-(x 2+2*x 3)+x 2 ≤ 2*(cutFrame.z-x 3)+1)
    (x 0-offset L x.degree) (x 1) (w-(x 1+2*x 2+3*x 3))
  simp only [charge,fee,ite_eq_left hf,ite_eq_left hs,Tilt.charge,Tickets.Fourth.fee,Tickets.Fourth.saved,he]
  omega

theorem billSplit (n w : ℕ) (cutFrame : Cuts) (L m : ℕ) :
    bill n w cutFrame L m + Tilt.bill n w cutFrame.z cutFrame.p cutFrame.r L m =
      Tilt.bill n w cutFrame.z cutFrame.P cutFrame.r L m + Tilt.bill n w cutFrame.zBound cutFrame.p cutFrame.R L m := by
  unfold bill Tilt.bill
  rw [tiles,firstCut n w cutFrame L,secondCut n w cutFrame L,commonCut n w cutFrame L]
  simp only [sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hf : first cutFrame (x 2) (x 3)
  · by_cases hs : second cutFrame (x 2) (x 3)
    · simpa only [hf,hs,true_or,true_and,if_true] using atomCharge hf hs w L m
    · simp [hf,hs,charge,fee,Tilt.charge]
  · by_cases hs : second cutFrame (x 2) (x 3)
    · simp [hf,hs,charge,fee,Tilt.charge]
    · simp [hf,hs]

theorem volumeSplit (n w : ℕ) (cutFrame : Cuts) (L d H : ℕ) :
    volume n w cutFrame L d H + Tilt.volume n w cutFrame.z cutFrame.p cutFrame.r L d H =
      Tilt.volume n w cutFrame.z cutFrame.P cutFrame.r L d H + Tilt.volume n w cutFrame.zBound cutFrame.p cutFrame.R L d H := by
  unfold volume Tilt.volume
  rw [tiles,firstCut n w cutFrame L,secondCut n w cutFrame L,commonCut n w cutFrame L]
  simp only [sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hf : first cutFrame (x 2) (x 3) <;> by_cases hs : second cutFrame (x 2) (x 3) <;> simp [hf,hs]


theorem splitSolve {a b c d e : ℕ} (h : a+b = c+d) (he : c+d = e+b) : a=e :=
  Nat.add_right_cancel (h.trans he)

variable {ι : Type} {C N : ℕ}
def facetCollect (k : Type) [Field k] (a w : ℕ) (cutFrame : Cuts) (L d n : ℕ) :=
  seriesSpace k (tiles a w cutFrame L) (fun x => n-d*x.degree)

instance facetFinite : Module.Finite k (facetCollect k a w cutFrame L d n) := space_finite

theorem facetPhysical (hz : cutFrame.zBound ≤ l) :
    facetCollect k a w cutFrame L d n ≤ Contact.physical k a w l d n := by
  intro F hF
  apply series_mem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := series_mem.mp hF x hx
  obtain ⟨hd,hw,h₃,_⟩ := tile.mp ha
  exact ⟨Contact.entry.mpr ⟨hd,hw,h₃.1.trans hz⟩,hb⟩

theorem facetMapped (α β : k) (a w : ℕ) (cutFrame : Cuts) (L m d n : ℕ) :
    (facetCollect k a w cutFrame L d n).map (channel α β m) ≤ targets α a w cutFrame L m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β m (series_mem.mp hF x hx).1 _

theorem facetEstimate [Fintype ι] (pin msg : ι → k) (hz : cutFrame.zBound ≤ l)
    (a w L m d n : ℕ) :
    volume a w cutFrame L d n ≤ Fintype.card ι * bill a w cutFrame L m +
      finrank k (vault pin msg m a w l d n) := by
  rw [show volume a w cutFrame L d n = finrank k (facetCollect k a w cutFrame L d n)
    from (series_dim ..).symm]
  refine (simultaneous (P:=fun i => Image (pin i) m) (V:=facetCollect k a w cutFrame L d n)
    (W:=vault pin msg m a w l d n) (fun i => channel (pin i) (msg i) m)
    (fun _ hF he => mem_vault.mpr
      ⟨facetPhysical hz hF,fun i => channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (facetMapped ..)).trans (targets_bound ..)

theorem facetBound [Fintype ι] (pin msg : ι → k) (hi : Fintype.card ι = 262144)
    (hz : cutFrame.zBound ≤ l) (hb : bill a w cutFrame L m = c) (hv : volume a w cutFrame L d n = C)
    (hu : 262144*c+N ≤ C) :
    N ≤ finrank k (vault pin msg m a w l d n) := by
  have h := facetEstimate pin msg hz a w L m d n
  rw [hi,hb,hv] at h
  omega

end Aster71.Bevel.Tilt.Mix
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Bevel.Tilt.Stair
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise



def ringBox (z p r c d : ℕ) := d ≤ z ∧ c+d ≤ p ∧ c+2*d ≤ r

structure Cuts where
  zBound : ℕ
  p : ℕ
  R : ℕ
  near : R ≤ 2*zBound+1
  admits : ℕ → ℕ → Prop
  ask : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  outer : ∀ c d, admits c d → d ≤ zBound ∧ c+2*d ≤ R
  inner : ∀ c d, ringBox zBound p R c d → admits c d
  bound : ∀ w m a b c d, ringBox zBound p R c d → ask w m a b c d ≤ Tickets.Fourth.fee w zBound p R m a b c d
  pick : ∀ w m a b c d, admits c d →
    ∃ z P r, z ≤ zBound ∧ p ≤ P ∧ r ≤ R ∧ r ≤ 2*z+1 ∧ ringBox z P r c d ∧
      ask w m a b c d = Tickets.Fourth.fee w z P r m a b c d ∧
      ∀ c' d', ringBox z P r c' d' → admits c' d'

def base (z p r : ℕ) (hr : r ≤ 2*z+1) : Cuts where
  zBound := z
  p := p
  R := r
  near := hr
  admits := ringBox z p r
  ask := fun w m a b c d => Tickets.Fourth.fee w z p r m a b c d
  outer := fun _ _ h => ⟨h.1,h.2.2⟩
  inner := fun _ _ h => h
  bound := fun _ _ _ _ _ _ _ => Nat.le_refl _
  pick := fun _ _ _ _ _ _ h =>
    ⟨z,p,r,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,hr,h,rfl,fun _ _ h' => h'⟩

def plus (cutFrame : Cuts) (z p r : ℕ) (hz : cutFrame.zBound ≤ z) (hp : p ≤ cutFrame.p) (hr : cutFrame.R ≤ r) (hn : r ≤ 2*z+1) : Cuts where
  zBound := z
  p := p
  R := r
  near := hn
  admits := fun c d => cutFrame.admits c d ∨ ringBox z p r c d
  ask := fun w m a b c d =>
    let u := cutFrame.ask w m a b c d
    let v := Tickets.Fourth.fee w z p r m a b c d
    if cutFrame.admits c d then if ringBox z p r c d then min u v else u else v
  outer := by
    intro c d h
    rcases h with he|he
    · have hh := cutFrame.outer c d he
      exact ⟨Nat.le_trans hh.1 hz,Nat.le_trans hh.2 hr⟩
    exact ⟨he.1,he.2.2⟩
  inner := fun _ _ h => Or.inr h
  bound := by
    intro w m a b c d h
    by_cases he : cutFrame.admits c d
    · simp only [ite_eq_left he,ite_eq_left h]
      omega
    simp only [ite_eq_right he]
    exact Nat.le_refl _
  pick := by
    intro w m a b c d h
    by_cases he : cutFrame.admits c d
    · obtain ⟨z',p',r',hz',hp',hr',hn',hb',eq',hi'⟩ := cutFrame.pick w m a b c d he
      by_cases hv : ringBox z p r c d
      · rcases Nat.le_total (cutFrame.ask w m a b c d) (Tickets.Fourth.fee w z p r m a b c d) with hle|hle
        · refine ⟨z',p',r',Nat.le_trans hz' hz,Nat.le_trans hp hp',Nat.le_trans hr' hr,hn',hb',?_,
            fun i j h' => Or.inl (hi' i j h')⟩
          simp only [ite_eq_left he,ite_eq_left hv,Nat.min_eq_left hle]
          exact eq'
        · refine ⟨z,p,r,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,hn,hv,?_,fun _ _ h' => Or.inr h'⟩
          simp only [ite_eq_left he,ite_eq_left hv,Nat.min_eq_right hle]
      · refine ⟨z',p',r',Nat.le_trans hz' hz,Nat.le_trans hp hp',Nat.le_trans hr' hr,hn',hb',?_,
          fun i j h' => Or.inl (hi' i j h')⟩
        simp only [ite_eq_left he,ite_eq_right hv,eq']
    refine ⟨z,p,r,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,hn,h.resolve_left he,?_,fun _ _ h' => Or.inr h'⟩
    simp only [ite_eq_right he]

variable {a b c d w m h i j l n p q r z : ℕ} {cutFrame : Cuts}

theorem feeInter {zBound P R : ℕ} (h : ringBox z p r c d) (hz : z ≤ zBound) (hp : p ≤ P) (hr : r ≤ R) (hn : r ≤ 2*z+1)
    (w m a b : ℕ) :
    Tickets.Fourth.fee w z p r m a b c d =
      max (Tickets.Fourth.fee w z P r m a b c d) (Tickets.Fourth.fee w zBound p R m a b c d) := by
  unfold ringBox at h
  have he := Tickets.Fourth.capMeet
    (by omega : z-d ≤ zBound-d) (by omega : p-(c+d) ≤ P-(c+d))
    (by omega : r-(c+2*d) ≤ R-(c+2*d)) (by omega : r-(c+2*d)+c ≤ 2*(z-d)+1)
    a b (w-(b+2*c+3*d))
  unfold Tickets.Fourth.fee Tickets.Fourth.saved
  rw [he]
  omega

theorem mixInter (h : ringBox cutFrame.zBound p cutFrame.R c d) (hz : cutFrame.zBound ≤ z) (hp : p ≤ cutFrame.p) (hr : cutFrame.R ≤ r)
    (w m a b : ℕ) :
    Tickets.Fourth.fee w cutFrame.zBound p cutFrame.R m a b c d =
      max (cutFrame.ask w m a b c d) (Tickets.Fourth.fee w z p r m a b c d) := by
  have h₀ : ringBox cutFrame.zBound cutFrame.p cutFrame.R c d := ⟨h.1,Nat.le_trans h.2.1 hp,h.2.2⟩
  have h₁ := cutFrame.bound w m a b c d h₀
  have h₂ := feeInter h hz hp hr cutFrame.near w m a b
  obtain ⟨z',p',r',hz',hp',hr',hn',hb',eq',hi'⟩ := cutFrame.pick w m a b c d (cutFrame.inner c d h₀)
  have h₃ : ringBox z' p r' c d := ⟨hb'.1,h.2.1,hb'.2.2⟩
  have h₄ := feeInter h₃ (Nat.le_trans hz' hz) (Nat.le_trans hp hp') (Nat.le_trans hr' hr) hn' w m a b
  have h₅ := feeInter h₃ hz' (Nat.le_refl p) hr' hn' w m a b
  omega

def pass (cutFrame : Cuts) (c d : ℕ) := cutFrame.admits c d
def fee (w : ℕ) (cutFrame : Cuts) (m a b c d : ℕ) := cutFrame.ask w m a b c d

theorem winner (hp : pass cutFrame c d) (w m a b : ℕ) :
    ∃ z p r, d ≤ z ∧ c+d ≤ p ∧ c+2*d ≤ r ∧
      fee w cutFrame m a b c d = Tickets.Fourth.fee w z p r m a b c d ∧
      ∀ c' d', d' ≤ z → c'+d' ≤ p → c'+2*d' ≤ r → pass cutFrame c' d' := by
  obtain ⟨z,p,r,_,_,_,_,hh,he,hi⟩ := cutFrame.pick w m a b c d hp
  exact ⟨z,p,r,hh.1,hh.2.1,hh.2.2,he,fun i j h₁ h₂ h₃ => hi i j ⟨h₁,h₂,h₃⟩⟩

theorem reduce {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    {J : Jet R} {S : Submodule K R} (hp : J.Hit)
    (hz : ∀ v, J.t^m ∣ v → v ∈ S)
    (hs : ∀ h a b c d, b+2*c+3*d ≤ w → pass cutFrame c d → h < fee w cutFrame m a b c d →
      J.raw h a b c d ∈ S)
    (hw : b+2*c+3*d ≤ w) (hc : pass cutFrame c d) : J.raw h a b c d ∈ S := by
  suffices ∀ i j h a b c d, b+2*c+3*d ≤ w → pass cutFrame c d → w-(b+2*c+3*d)< i → w-(c+2*d)<j →
      J.raw h a b c d ∈ S from this (w+1) (w+1) _ _ _ _ _ hw hc (by omega) (by omega)
  intro i
  induction i with
  | zero => intros;omega
  | succ i ih =>
    intro j
    induction j with
    | zero => intros;omega
    | succ j jh =>
      intro h a b c d h₁ h₂ h₃ h₄
      by_cases hh : h < fee w cutFrame m a b c d
      · exact hs _ _ _ _ _ h₁ h₂ hh
      obtain ⟨z,p,r,hd,hct,hcp,he,hn⟩ := winner h₂ w m a b
      rw [he] at hh
      apply Tickets.Fourth.exchange hp h₁ hd hct hcp (le_of_not_gt hh) hz
      intro h' a' b' c' d' h₅ h₆ h₇ h₈ hct2 hcp2
      have hu := hn c' d' h₈ hct2 hcp2
      by_cases h₉ : b+2*c+3*d = b'+2*c'+3*d'
      · exact jh _ _ _ _ _ h₆ hu (by omega) (by omega)
      exact ih (w+1) _ _ _ _ _ h₆ hu (by omega) (by omega)


def tiles (n w : ℕ) (cutFrame : Cuts) (L : ℕ) :=
  (Bevel.tiles n w w w L).filter fun x => pass cutFrame (x 2) (x 3)
theorem tile {x : Shape} {L : ℕ} : x ∈ tiles n w cutFrame L ↔
    x.degree ≤ n ∧ ord x ≤ w ∧ pass cutFrame (x 2) (x 3) ∧ x.degree+(x 1+x 2+x 3) ≤ L := by
  rw [tiles,mem_filter,Bevel.tile,ord_eq]
  constructor
  · rintro ⟨⟨ha,hw,_,_,hl⟩,hp⟩
    exact ⟨ha,hw,hp,hl⟩
  · rintro ⟨ha,hw,hp,hl⟩
    exact ⟨⟨ha,hw,by omega,by omega,hl⟩,hp⟩
theorem sliceTiles (n w z p r L : ℕ) :
    Tilt.tiles n w z p r L =
    (Bevel.tiles n w w w L).filter fun x => ringBox z p r (x 2) (x 3) := by
  ext x
  rw [Tilt.tile,mem_filter,Bevel.tile,ringBox,ord_eq]
  omega

local notation "Coord" => Fin 4

variable {k : Type} [Field k] {L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



def charge (w : ℕ) (cutFrame : Cuts) (L m : ℕ) (x : Shape) :=
  let i := offset L x.degree
  fee w cutFrame (m-i) (x 0-i) (x 1) (x 2) (x 3)

def bill (n w : ℕ) (cutFrame : Cuts) (L m : ℕ) := ∑ x ∈ tiles n w cutFrame L,charge w cutFrame L m x
def keys (n w : ℕ) (cutFrame : Cuts) (L m : ℕ) := (tiles n w cutFrame L).sigma (fun x => range (charge w cutFrame L m x))
theorem keys_card (m : ℕ) : (keys n w cutFrame L m).card = bill n w cutFrame L m := by
  simp [keys,card_sigma,bill]

def targets (α : k) (n w : ℕ) (cutFrame : Cuts) (L m : ℕ) : Submodule k (Image α m) :=
  Submodule.span k (Set.range fun j : ↥(keys n w cutFrame L m) => col α m j.val.1 j.val.2)

instance finite_targets : Module.Finite k (targets α n w cutFrame L m) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem targets_bound (α : k) (m : ℕ) :
    finrank k (targets α n w cutFrame L m) ≤ bill n w cutFrame L m := by
  rw [targets,←keys_card,←Fintype.card_coe]
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  exact Fintype.card_range_le _

theorem key_mem (hx : x ∈ tiles n w cutFrame L) (hi : i < charge w cutFrame L m x) (α : k) :
    col α m x i ∈ targets α n w cutFrame L m :=
  Submodule.subset_span (Set.mem_range.mpr
    ⟨⟨⟨x,i⟩,mem_sigma.mpr ⟨hx,mem_range.mpr hi⟩⟩,rfl⟩)

theorem raw_tile (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hc : pass cutFrame c d) (htop : a+b+c+d+(b+c+d) ≤ L) : project α m ((unitJet α).raw h a b c d) ∈ targets α n w cutFrame L m := by

  let q := a+b+c+d
  let i := offset L q
  have hi : i ≤ a := by
    unfold i offset q
    omega
  let J := unitJet α
  let U := (targets α n w cutFrame L m).comap (project α m)
  let V := U.comap ((homogeneousComponent q).restrictScalars k)
  let coveredSubspace := V.comap (LinearMap.mulLeft k (J.u^i))
  have raw (h a b c d : ℕ) : J.u^i * J.raw h a b c d = J.raw h (i+a) b c d := by
    simp only [Jet.raw,pow_add]
    ring
  have hz : ∀ v, J.t^(m-i) ∣ v → v ∈ coveredSubspace := by
    intro v hv
    change project α m (homogeneousComponent q (J.u^i * v)) ∈ targets α n w cutFrame L m
    have hh : project α m (homogeneousComponent q (J.u^i * v)) = 0 := by
      rw [project_zero]
      have hh : J.t^m ∣ J.u^i * v := by
        refine (pow_dvd_pow _ (show m ≤ i+(m-i) by omega)).trans ?_
        rw [pow_add]
        exact mul_dvd_mul (pow_dvd_pow_of_dvd (contact α).first _) hv
      change lineX α^m ∣ _ at hh
      rw [lineX,←map_pow,C_dvd_iff_dvd_coeff] at hh ⊢
      intro x
      rw [coeff_homogeneousComponent]
      split
      · exact hh x
      exact dvd_zero _
    rw [hh]
    exact Submodule.zero_mem _
  have hs : ∀ h a b c d,b+2*c+3*d ≤ w → pass cutFrame c d →
      h < fee w cutFrame (m-i) a b c d →
      J.raw h a b c d ∈ coveredSubspace := by
    intro h a b c d hw hc hh
    change project α m (homogeneousComponent q (J.u^i * J.raw h a b c d)) ∈ targets α n w cutFrame L m
    rw [raw,homogeneousComponent_of_mem (raw_hom ..)]
    split
    · rename_i he
      have heq : i+a+b+c+d = q := by omega
      refine key_mem (x:=vec (i+a) b c d) (tile.mpr ?_) ?_ α
      · have he' : i+a+b+c+d+(b+c+d) ≤ L := by
          have hi' : i = 2*q-L := rfl
          omega
        have hq : q ≤ n := ha
        rw [deg_eq,ord_eq]
        exact ⟨show i+a+b+c+d ≤ n by omega,hw,hc,he'⟩
      rw [charge,deg_eq]
      change h < fee w cutFrame (m-offset L (i+a+b+c+d)) (i+a-offset L (i+a+b+c+d)) b c d
      rw [heq,show offset L q = i by rfl,Nat.add_sub_cancel_left]
      exact hh
    rw [map_zero]
    exact Submodule.zero_mem _
  have hh := reduce (h:=h) (a:=a-i) (contact α) hz hs hw hc
  change project α m (homogeneousComponent q (J.u^i * J.raw h (a-i) b c d)) ∈ targets α n w cutFrame L m at hh
  rw [raw,Nat.add_sub_of_le hi] at hh
  rwa [homogeneousComponent_eq_self (raw_hom ..)] at hh

theorem raw_times (α : k) (h m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hc : pass cutFrame c d) (htop : a+b+c+d+(b+c+d) ≤ L) (P : Polynomial k) :
    project α m (cc P*(unitJet α).raw h a b c d) ∈ targets α n w cutFrame L m := by
  induction P using Polynomial.induction_on generalizing h with
  | C x =>
    rw [←inner_smul,map_smul]
    exact Submodule.smul_mem _ _ (raw_tile α h m ha hw hc htop)
  | add P Q ih ih' =>
    rw [map_add,add_mul,map_add]
    exact Submodule.add_mem _ (ih h) (ih' h)
  | monomial i x ih =>
    rw [pow_succ,←mul_assoc,map_mul cc]
    have he (Q : Form k) : Q*cc Polynomial.X*(unitJet α).raw h a b c d =
        Q*(unitJet α).raw (h+1) a b c d + α • (Q*(unitJet α).raw h a b c d) := by
      rw [raw_succ,inner_smul,lineX,localX,map_sub]
      ring
    rw [he,map_add,map_smul]
    exact Submodule.add_mem _ (ih _) (Submodule.smul_mem _ _ (ih _))

theorem shifted_times (α β : k) (m : ℕ) (ha : a+b+c+d ≤ n) (hw : b+2*c+3*d ≤ w)
    (hc : pass cutFrame c d) (htop : a+b+c+d+(b+c+d) ≤ L) (P : Polynomial k) :
    project α m (cc P*(cc (Polynomial.C β)+lead α)^a*(xx 0)^b*(-xx 1)^c*(xx 2)^d) ∈
      targets α n w cutFrame L m := by
  rw [add_comm _ (lead α),add_pow,mul_sum,sum_mul,sum_mul,sum_mul,map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
  have ht := raw_times (L:=L) α 0 m (a:=i) (by omega : i+b+c+d ≤ n) hw hc
    (by omega)
    (P*Polynomial.C β^(a-i)*(a.choose i:Polynomial k))
  rw [map_mul cc,map_mul cc,map_pow cc,map_natCast cc] at ht
  simp only [unitJet,Jet.raw,pow_zero,one_mul] at ht
  convert ht using 2
  ring

theorem mono_tile (α β : k) (m : ℕ) (hx : x ∈ tiles n w cutFrame L) (P : Polynomial k) :
    channel α β m (monomial x P) ∈ targets α n w cutFrame L m := by
  obtain ⟨ha,hw,hc,htop⟩ := tile.mp hx
  rw [deg_eq] at ha
  rw [ord_eq] at hw
  rw [deg_eq] at htop
  change project α m (tube α β (monomial x P)) ∈ _
  rw [mono_eq]
  simp only [map_mul (tube α β),map_pow (tube α β),tube_C,tube_X,Matrix.cons_val]
  have ht := shifted_times α β m ha hw hc htop (P*2^(x 2)*6^(x 3))
  rw [map_mul cc,map_mul cc,map_pow cc,map_pow cc,map_ofNat cc,map_ofNat cc] at ht
  change project α m (cc P * (cc (Polynomial.C β)+lead α)^(x 0) * xx 0^(x 1) *
    (-2*xx 1)^(x 2)*(6*xx 2)^(x 3)) ∈ _
  rw [show -2*xx 1=2*(-xx 1) by ring,mul_pow,mul_pow]
  convert ht using 2
  ring



/-- Pay the fourth cap and the slope on the same monomial. -/
def volume (a w : ℕ) (cutFrame : Cuts) (L d n : ℕ) :=
  ∑ x ∈ tiles a w cutFrame L, (n-d*x.degree)


theorem billBase (n w z p r L m : ℕ) (hr : r ≤ 2*z+1) :
    bill n w (base z p r hr) L m = Tilt.bill n w z p r L m := by
  rw [bill,Tilt.bill,tiles,sliceTiles] <;> rfl
theorem volumeBase (n w z p r L d H : ℕ) (hr : r ≤ 2*z+1) :
    volume n w (base z p r hr) L d H = Tilt.volume n w z p r L d H := by
  rw [volume,Tilt.volume,tiles,sliceTiles] <;> rfl

theorem inCommon (hz : cutFrame.zBound ≤ z) (hp : p ≤ cutFrame.p) (hr : cutFrame.R ≤ r) (c d : ℕ) :
    ringBox cutFrame.zBound p cutFrame.R c d ↔ cutFrame.admits c d ∧ ringBox z p r c d := by
  constructor
  · intro hh
    exact ⟨cutFrame.inner _ _ ⟨hh.1,hh.2.1.trans hp,hh.2.2⟩,hh.1.trans hz,hh.2.1,hh.2.2.trans hr⟩
  · rintro ⟨he,hv⟩
    have hh := cutFrame.outer c d he
    exact ⟨hh.1,hv.2.1,hh.2⟩

theorem billStep (n w L m : ℕ) (cutFrame : Cuts) (z p r : ℕ)
    (hz : cutFrame.zBound ≤ z) (hp : p ≤ cutFrame.p) (hr : cutFrame.R ≤ r) (hn : r ≤ 2*z+1) :
    bill n w (plus cutFrame z p r hz hp hr hn) L m + Tilt.bill n w cutFrame.zBound p cutFrame.R L m =
      bill n w cutFrame L m + Tilt.bill n w z p r L m := by
  unfold bill Tilt.bill
  simp only [tiles,sliceTiles,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases he : cutFrame.admits (x 2) (x 3)
  · by_cases hv : ringBox z p r (x 2) (x 3)
    · have hh := (inCommon hz hp hr (x 2) (x 3)).mpr ⟨he,hv⟩
      have hx := mixInter hh hz hp hr w (m-offset L x.degree) (x 0-offset L x.degree) (x 1)
      simp only [pass,plus,he,hv,hh,true_or,ite_true,charge,fee,Tilt.charge,hx]
      omega
    · simp [pass,plus,charge,fee,he,hv,inCommon hz hp hr]
  · by_cases hv : ringBox z p r (x 2) (x 3)
    · simp [pass,plus,charge,fee,Tilt.charge,he,hv,inCommon hz hp hr]
    · simp [pass,plus,he,hv,inCommon hz hp hr]

theorem volumeStep (n w L d H : ℕ) (cutFrame : Cuts) (z p r : ℕ)
    (hz : cutFrame.zBound ≤ z) (hp : p ≤ cutFrame.p) (hr : cutFrame.R ≤ r) (hn : r ≤ 2*z+1) :
    volume n w (plus cutFrame z p r hz hp hr hn) L d H + Tilt.volume n w cutFrame.zBound p cutFrame.R L d H =
      volume n w cutFrame L d H + Tilt.volume n w z p r L d H := by
  unfold volume Tilt.volume
  simp only [tiles,sliceTiles,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases he : cutFrame.admits (x 2) (x 3) <;> by_cases hv : ringBox z p r (x 2) (x 3) <;>
    simp [pass,plus,he,hv,inCommon hz hp hr]


theorem splitSolve {a b c d e : ℕ} (h : a+b = c+d) (he : c+d = e+b) : a=e :=
  Nat.add_right_cancel (h.trans he)

theorem tailSolve {a b c d e u : ℕ} (h : a+(b+u) = c+(d+u)) (he : c+d = e+b) : a=e := by
  rw [← Nat.add_assoc,← Nat.add_assoc] at h
  exact splitSolve (Nat.add_right_cancel h) he

theorem billSolve (cutFrame cutNext : Cuts) (z p r zBound R : ℕ)
    (hz : cutFrame.zBound ≤ z) (hp : p ≤ cutFrame.p) (hr : cutFrame.R ≤ r) (hn : r ≤ 2*z+1)
    (hY : cutNext = plus cutFrame z p r hz hp hr hn) (hZ : cutFrame.zBound = zBound) (hR : cutFrame.R = R)
    {n w L m a b c d : ℕ}
    (h₀ : bill n w cutFrame L m = a) (h₁ : Tilt.bill n w z p r L m = b)
    (h₂ : Tilt.bill n w zBound p R L m = c) (h₃ : a+b=d+c) :
    bill n w cutNext L m = d := by
  subst cutNext zBound R
  have h := billStep n w L m cutFrame z p r hz hp hr hn
  rw [h₀,h₁,h₂] at h
  exact splitSolve h h₃

theorem longSolve (cutFrame cutNext : Cuts) (z p r zBound R : ℕ)
    (hz : cutFrame.zBound ≤ z) (hp : p ≤ cutFrame.p) (hr : cutFrame.R ≤ r) (hn : r ≤ 2*z+1)
    (hY : cutNext = plus cutFrame z p r hz hp hr hn) (hZ : cutFrame.zBound = zBound) (hR : cutFrame.R = R)
    {n w L m a b c d v : ℕ}
    (h₀ : bill n w cutFrame L m = a) (h₁ : Tilt.bill n w z p r L m = b+v)
    (h₂ : Tilt.bill n w zBound p R L m = c+v) (h₃ : a+b=d+c) :
    bill n w cutNext L m = d := by
  subst cutNext zBound R
  have h := billStep n w L m cutFrame z p r hz hp hr hn
  rw [h₀,h₁,h₂] at h
  exact tailSolve h h₃

theorem volumeSolve (cutFrame cutNext : Cuts) (z p r zBound R : ℕ)
    (hz : cutFrame.zBound ≤ z) (hp : p ≤ cutFrame.p) (hr : cutFrame.R ≤ r) (hn : r ≤ 2*z+1)
    (hY : cutNext = plus cutFrame z p r hz hp hr hn) (hZ : cutFrame.zBound = zBound) (hR : cutFrame.R = R)
    {n w L K H a b c d : ℕ}
    (h₀ : volume n w cutFrame L K H = a) (h₁ : Tilt.volume n w z p r L K H = b)
    (h₂ : Tilt.volume n w zBound p R L K H = c) (h₃ : a+b=d+c) :
    volume n w cutNext L K H = d := by
  subst cutNext zBound R
  have h := volumeStep n w L K H cutFrame z p r hz hp hr hn
  rw [h₀,h₁,h₂] at h
  exact splitSolve h h₃

variable {ι : Type} {C N : ℕ}
def facetCollect (k : Type) [Field k] (a w : ℕ) (cutFrame : Cuts) (L d n : ℕ) :=
  seriesSpace k (tiles a w cutFrame L) (fun x => n-d*x.degree)

instance facetFinite : Module.Finite k (facetCollect k a w cutFrame L d n) := space_finite

theorem facetPhysical (hz : cutFrame.zBound ≤ l) :
    facetCollect k a w cutFrame L d n ≤ Contact.physical k a w l d n := by
  intro F hF
  apply series_mem.mpr
  intro x hx
  obtain ⟨ha,hb⟩ := series_mem.mp hF x hx
  obtain ⟨hd,hw,h₃,_⟩ := tile.mp ha
  exact ⟨Contact.entry.mpr ⟨hd,hw,(cutFrame.outer _ _ h₃).1.trans hz⟩,hb⟩

theorem facetMapped (α β : k) (a w : ℕ) (cutFrame : Cuts) (L m d n : ℕ) :
    (facetCollect k a w cutFrame L d n).map (channel α β m) ≤ targets α a w cutFrame L m := by
  rintro _ ⟨F,hF,rfl⟩
  rw [F.as_sum,map_sum]
  exact Submodule.sum_mem _ fun x hx => mono_tile α β m (series_mem.mp hF x hx).1 _

theorem facetEstimate [Fintype ι] (pin msg : ι → k) (hz : cutFrame.zBound ≤ l)
    (a w L m d n : ℕ) :
    volume a w cutFrame L d n ≤ Fintype.card ι * bill a w cutFrame L m +
      finrank k (vault pin msg m a w l d n) := by
  rw [show volume a w cutFrame L d n = finrank k (facetCollect k a w cutFrame L d n)
    from (series_dim ..).symm]
  refine (simultaneous (P:=fun i => Image (pin i) m) (V:=facetCollect k a w cutFrame L d n)
    (W:=vault pin msg m a w l d n) (fun i => channel (pin i) (msg i) m)
    (fun _ hF he => mem_vault.mpr
      ⟨facetPhysical hz hF,fun i => channel_ker.mp (LinearMap.mem_ker.mpr (he i))⟩)).trans ?_
  apply Nat.add_le_add_right
  rw [←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ =>
    (Submodule.finrank_mono (facetMapped ..)).trans (targets_bound ..)

theorem facetBound [Fintype ι] (pin msg : ι → k) (hi : Fintype.card ι = 262144)
    (hz : cutFrame.zBound ≤ l) (hb : bill a w cutFrame L m = c) (hv : volume a w cutFrame L d n = C)
    (hu : 262144*c+N ≤ C) :
    N ≤ finrank k (vault pin msg m a w l d n) := by
  have h := facetEstimate pin msg hz a w L m d n
  rw [hi,hb,hv] at h
  omega

end Aster71.Bevel.Tilt.Stair
end

noncomputable section
namespace Aster71.Bevel.Tilt
open Aster71.Contact Finset Module
open scoped Classical
variable {a w z p R y m c C : ℕ}
theorem facetTail (hg : Guards a w z p R y m) (hr : Rim a w z p R m)
    (ha : Hinge.allowed a w z p m = true)
    (ht : m+w ≤ a+2*z+4) (hs : m+w+y ≤ a+4*z)
    (hp : packed36 w z p R m = 36*(C:ℤ))
    (hv : Hinge.value a w z p m = 12*((c+C+fastLine a w y m:ℕ):ℤ)) :
    bill a w z p R (a+w-y) m = c + Hinge.correction a w p m := by
  have h := Hinge.bill_value (Hinge.allowed_scope ha)
  rw [facetNoTrim ht,hv,fastLine_eq] at h
  have h₁ := balance hr
  rw [reindex hr] at h₁
  rw [packed_eq] at hp
  have h₂ := delta hr
  rw [flat,charge_sum hg,split_gain,facetNoSurplus hs] at h₂
  omega


end Aster71.Bevel.Tilt
end
end

section
section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tickets.Fourth
variable {a b c s e f v V U : ℕ}

def ceilingPay (a b c s f : ℕ) := min (gain a b c s f) (earned a b s (2*f))

theorem ceiling_upper (a b c s e f v : ℕ) :
    capGain a b c s e f v ≤ ceilingPay a b c s f := by
  rw [ceilingPay,capDisplay]
  apply le_min
  · exact (min_le_left ..).trans (gainIncrease (min_le_right ..) ..)
  · exact (min_le_right ..).trans (paidIncrease (by unfold coinCount; omega) ..)

theorem ceiling_lower (h : V ≤ ceilingPay a b c s f) (he : V ≤ 3*e)
    (hv : 2*V ≤ 3*v) : V ≤ capGain a b c s e f v := by
  have hg : V ≤ gain a b c s f := h.trans (min_le_left ..)
  have hp : V ≤ earned a b s (2*f) := h.trans (min_le_right ..)
  simp only [gain,limit,le_min_iff] at hg
  simp only [earned,le_min_iff] at hp
  rw [capDisplay]
  apply le_min
  · simp only [gain,limit,le_min_iff]
    refine ⟨⟨by omega,by omega⟩,⟨⟨by omega,by omega⟩,by omega,by omega⟩,by omega,by omega⟩
  · rw [coinCount,paidMeet,paidMeet]
    simp only [earned,le_min_iff]
    refine ⟨⟨by omega,by omega,by omega⟩,⟨by omega,by omega,by omega⟩,
      by omega,by omega,by omega⟩

theorem ceiling_eq (he : min U (3*s) ≤ 3*e) (hv : 2*min U (3*s) ≤ 3*v) :
    U - capGain a b c s e f v = U - ceilingPay a b c s f := by
  let V := min U (ceilingPay a b c s f)
  have hs : ceilingPay a b c s f ≤ 3*s :=
    (min_le_left ..).trans ((min_le_right ..).trans
      ((min_le_left ..).trans ((min_le_left ..).trans (min_le_left ..))))
  have ht : V ≤ min U (3*s) := by unfold V;omega
  have hh : V ≤ capGain a b c s e f v :=
    ceiling_lower (min_le_right ..) (ht.trans he) (by omega)
  have h' := ceiling_upper a b c s e f v
  unfold V at hh
  omega
end Aster71.Tickets.Fourth

namespace Aster71.Bevel.Tilt
open Aster71.Contact Finset
open scoped Classical
variable {a w m z p R y t : ℕ} {x : Shape}

structure Wide (a w m y z R : ℕ) : Prop where
  slope : 2*w ≤ a
  edge : 2*y ≤ w
  cap : y ≤ R
  near : R ≤ 2*z+1
  gap : m+w+y+2 ≤ a+2*R

def common (w p m t : ℕ) (x : Shape) := m-x 0-
  Tickets.Fourth.ceilingPay (x 0-t) (x 1) (x 2) (w-(x 1+2*x 2+3*x 3)) (p-(x 2+x 3))

theorem commonFee (h : Wide a w m y z R) (hw : ord x ≤ w)
    (hb : a-x.degree+(x 2+2*x 3)<y) (ht : t ≤ x 0) :
    Tickets.Fourth.fee w z p R (m-t) (x 0-t) (x 1) (x 2) (x 3) = common w p m t x := by
  have hh := deg_eq x
  rw [ord_eq] at hw
  have hz := h.near
  have hc := h.cap
  have hg := h.gap
  let s := w-(x 1+2*x 2+3*x 3)
  have he : min (m-x 0) (3*s) ≤ 3*(z-x 3) := by unfold s;omega
  have hv : 2*min (m-x 0) (3*s) ≤ 3*(R-(x 2+2*x 3)) := by unfold s;omega
  unfold Tickets.Fourth.fee Tickets.Fourth.saved common
  rw [←Nat.sub_sub,show m-t-(x 0-t) = m-x 0 by omega]
  exact Tickets.Fourth.ceiling_eq he hv

theorem paidOffset {a b c d n L : ℕ} (hn : n = a+b+c+d) (ht : n+(b+c+d) ≤ L) :
    offset L n ≤ a := by unfold offset; omega

theorem commonPaid (h : Wide a w m y z R) (hx : x ∈ physical a w z p R)
    (hb : a-x.degree+(x 2+2*x 3)<y) :
    paid a w z p R y m x =
      if x.degree+(x 1+x 2+x 3) ≤ a+w-y then common w p m (offset (a+w-y) x.degree) x else 0 := by
  obtain ⟨ht,hr⟩ := mem_filter.mp hx
  obtain ⟨ha,hw,hz,hp⟩ := Hinge.inside.mp ht
  have hh := deg_eq x
  unfold paid charge
  simp only [tile,ha,hw,hz,hp,hr,true_and]
  split
  · rename_i htop
    exact commonFee h hw hb (paidOffset hh htop)
  rfl

theorem wideOff (h₁ : 2*w ≤ a) (h₂ : 2*y ≤ w) (hx₀ : x ∈ physical a w z p R)
    (he : y ≤ a-x.degree+(x 2+2*x 3)) :
    released w z p R m x = paid a w z p R y m x := by
  obtain ⟨hx,hc⟩ := mem_filter.mp hx₀
  obtain ⟨ha,hw,hd,hp⟩ := Hinge.inside.mp hx
  have hh := deg_eq x
  rw [ord_eq] at hw
  have ht : x ∈ tiles a w z p R (a+w-y) := by
    exact tile.mpr ⟨ha,(Hinge.inside.mp hx).2.1,hd,hp,hc,by omega⟩
  by_cases ho : offset (a+w-y) x.degree = 0
  · simp only [paid,if_pos ht,charge,released,ho,Nat.sub_zero]
  unfold offset at ho
  let t := offset (a+w-y) x.degree
  let v := w-(x 1+2*x 2+3*x 3)
  have hv : v ≤ x 0-t := by unfold v t offset;omega
  rw [paid,if_pos ht,released,charge]
  dsimp only [Tickets.Fourth.fee,Tickets.Fourth.saved]
  rw [tall_gain (show v ≤ x 0 by omega),tall_gain hv]
  generalize Tickets.Fourth.capGain v (x 1) (x 2) v (z-x 3) (p-(x 2+x 3)) (R-(x 2+2*x 3)) = g
  have ha' : t ≤ x 0 := by unfold t offset;omega
  change m-(x 0+_) = m-t-(x 0-t+_)
  omega

theorem wideSum (a w z p R y m : ℕ) :
    (∑ x ∈ physical a w z p R,paid a w z p R y m x) = bill a w z p R (a+w-y) m := by
  have hs : tiles a w z p R (a+w-y) ⊆ physical a w z p R := by
    intro x hx
    obtain ⟨ha,hw,hd,hp,hr,_⟩ := tile.mp hx
    exact mem_filter.mpr ⟨Hinge.inside.mpr ⟨ha,hw,hd,hp⟩,hr⟩
  rw [←sum_subset hs (f:=paid a w z p R y m) (fun x _ hx => by rw [paid,if_neg hx])]
  exact sum_congr rfl fun x hx => by rw [paid,if_pos hx]

theorem ample (ha : 2*w ≤ a) (p z m R : ℕ) : flat a w z p R m = bill a w z p R (a+w) m := by
  rw [flat,←Nat.sub_zero (a+w),←wideSum]
  exact sum_congr rfl fun x hx => wideOff (y:=0) ha (Nat.zero_le w) hx (Nat.zero_le _)

theorem wideBalance {zBound T : ℕ} (h₀ : Wide a w m y z R) (h₁ : Wide a w m y zBound T)
    (hz : z ≤ zBound) (hr : R ≤ T) (p : ℕ) :
    bill a w zBound p T (a+w) m + bill a w z p R (a+w-y) m =
    bill a w z p R (a+w) m + bill a w zBound p T (a+w-y) m := by
  rw [←ample h₀.slope,←ample h₀.slope,←wideSum,←wideSum,flat,flat]
  have hs : physical a w z p R ⊆ physical a w zBound p T := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨ha,hw,hd,hp⟩ := Hinge.inside.mp hx
    exact mem_filter.mpr ⟨Hinge.inside.mpr ⟨ha,hw,hd.trans hz,hp⟩,he.trans hr⟩
  have h₃ : ∀ x ∈ physical a w zBound p T \ physical a w z p R,
      released w zBound p T m x = paid a w zBound p T y m x := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    apply wideOff h₁.slope h₁.edge hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨ha,hw,hd,hp⟩ := Hinge.inside.mp hx
    have ht := h₀.cap
    have hnear := h₀.near
    by_contra h
    apply hn
    exact mem_filter.mpr ⟨Hinge.inside.mpr ⟨ha,hw,by omega,hp⟩,by omega⟩
  have h₄ : ∀ x ∈ physical a w z p R,
      released w zBound p T m x + paid a w z p R y m x =
      released w z p R m x + paid a w zBound p T y m x := by
    intro x hx
    have hx' := hs hx
    by_cases hb : a-x.degree+(x 2+2*x 3)<y
    · have hw := (Hinge.inside.mp (mem_filter.mp hx).1).2.1
      rw [commonPaid h₀ hx hb,commonPaid h₁ hx' hb]
      have hu (zBound T : ℕ) (h : Wide a w m y zBound T) :
          released w zBound p T m x = common w p m 0 x := by
        simpa only [Nat.sub_zero,released] using
          (commonFee (p:=p) h hw hb (Nat.zero_le (x 0)))
      rw [hu zBound T h₁,hu z R h₀]
    rw [wideOff h₁.slope h₁.edge hx' (by omega),wideOff h₀.slope h₀.edge hx (by omega),add_comm]
  rw [←sum_sdiff hs (f:=released w zBound p T m),←sum_sdiff hs (f:=paid a w zBound p T y m)]
  rw [sum_congr rfl h₃,add_assoc,←sum_add_distrib,sum_congr rfl h₄,sum_add_distrib]
  exact Nat.add_left_comm _ _ _
end Aster71.Bevel.Tilt

namespace Aster71.Bevel.Tilt.Stair
theorem neutralSolve {a b c d e h i m n u : ℕ} (hs : a+b = c+d) (hb : h+b = i+d)
    (hx : h=m+u) (hy : i=n+u) (he : c+m=e+n) : a=e := by omega
end Aster71.Bevel.Tilt.Stair

namespace Aster71.Bevel.Tilt.Stair
theorem adjustSolve (cutFrame cutNext : Cuts) (z p r zBound R : ℕ)
    (hz : cutFrame.zBound ≤ z) (hp : p ≤ cutFrame.p) (hr : cutFrame.R ≤ r) (hn : r ≤ 2*z+1)
    (hY : cutNext = plus cutFrame z p r hz hp hr hn) (hZ : cutFrame.zBound = zBound) (hR : cutFrame.R = R)
    {n w y m a b c d v : ℕ} (hL : Wide n w m y zBound R) (hU : Wide n w m y z r)
    (h₀ : bill n w cutFrame (n+w-y) m = a) (h₁ : Tilt.bill n w z p r (n+w) m = b+v)
    (h₂ : Tilt.bill n w zBound p R (n+w) m = c+v) (h₃ : a+b=d+c) :
    bill n w cutNext (n+w-y) m = d := by
  subst cutNext zBound R
  have h := billStep n w (n+w-y) m cutFrame z p r hz hp hr hn
  rw [h₀] at h
  exact neutralSolve h (wideBalance hL hU hz hr p) h₁ h₂ h₃
end Aster71.Bevel.Tilt.Stair

end
end

section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Stair
open Aster71.Contact Finset Module
open scoped Classical
variable {k ι : Type} [Field k]
def cutSeed0 : Cuts := base 25 49 50 (by decide)
def cutSeed1 : Cuts := plus cutSeed0 26 48 52 (by decide) (by decide) (by decide) (by decide)
def cutSeed2 : Cuts := plus cutSeed1 26 47 53 (by decide) (by decide) (by decide) (by decide)
def cutSeed3 : Cuts := plus cutSeed2 27 46 54 (by decide) (by decide) (by decide) (by decide)
def cutSeed4 : Cuts := plus cutSeed3 27 45 55 (by decide) (by decide) (by decide) (by decide)
def cutSeed : Cuts := plus cutSeed4 30 44 61 (by decide) (by decide) (by decide) (by decide)
def cutLeft0 : Cuts := base 20 39 40 (by decide)
def cutLeft1 : Cuts := plus cutLeft0 21 38 42 (by decide) (by decide) (by decide) (by decide)
def cutLeft2 : Cuts := plus cutLeft1 21 37 43 (by decide) (by decide) (by decide) (by decide)
def cutLeft3 : Cuts := plus cutLeft2 22 36 44 (by decide) (by decide) (by decide) (by decide)
def cutLeft4 : Cuts := plus cutLeft3 22 35 45 (by decide) (by decide) (by decide) (by decide)
def cutLeft : Cuts := plus cutLeft4 24 34 49 (by decide) (by decide) (by decide) (by decide)
def cutRight0 : Cuts := base 19 38 38 (by decide)
def cutRight1 : Cuts := plus cutRight0 20 37 40 (by decide) (by decide) (by decide) (by decide)
def cutRight2 : Cuts := plus cutRight1 20 36 41 (by decide) (by decide) (by decide) (by decide)
def cutRight3 : Cuts := plus cutRight2 21 35 42 (by decide) (by decide) (by decide) (by decide)
def cutRight4 : Cuts := plus cutRight3 21 34 43 (by decide) (by decide) (by decide) (by decide)
def cutRight : Cuts := plus cutRight4 23 33 47 (by decide) (by decide) (by decide) (by decide)
def Regular (S : Cuts) := ∀ w m t a b c d, S.ask w (m-t) a b c d = S.ask w m a b c d - t
theorem regularBase {z p r : ℕ} {hr : r ≤ 2*z+1} : Regular (base z p r hr) := by
  intro w m t a b c d
  simp only [base,Tickets.Fourth.fee]
  omega
theorem regularPlus {S : Cuts} {z p r : ℕ} {hz : S.zBound ≤ z} {hp : p ≤ S.p}
    {hr : S.R ≤ r} {hn : r ≤ 2*z+1} (h : Regular S) : Regular (plus S z p r hz hp hr hn) := by
  intro w m t a b c d
  have he := h w m t a b c d
  simp only [plus,he,Tickets.Fourth.fee]
  split_ifs <;> omega
theorem regularEarly {S : Cuts} (h : Regular S) (w L m t : ℕ) (x : Shape) :
    min t (charge w S L m x) + charge w S L (m-t) x = charge w S L m x := by
  unfold charge fee
  dsimp only
  rw [show m-t-offset L x.degree = m-offset L x.degree-t by omega,
    h w (m-offset L x.degree) t (x 0-offset L x.degree) (x 1) (x 2) (x 3)]
  exact (show ∀ n : ℕ, min t n + (n-t) = n by intro n; omega) _

theorem rightRegular : Regular cutRight := by
  unfold cutRight cutRight4 cutRight3 cutRight2 cutRight1 cutRight0
  exact regularPlus (regularPlus (regularPlus (regularPlus (regularPlus regularBase))))
theorem rightCovered {c d i j : ℕ} (hc : pass cutRight c d)
    (h₁ : i+j ≤ c+d+1) (h₂ : j ≤ d+1) (h₃ : i+2*j ≤ c+2*d+2) :
    pass cutLeft i j := by
  simp only [pass,cutLeft0,cutLeft1,cutLeft2,cutLeft3,cutLeft4,cutLeft,cutRight0,cutRight1,cutRight2,cutRight3,cutRight4,cutRight,base,plus,ringBox] at hc ⊢
  omega

end Aster71.Bevel.Tilt.Stair
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Stair
open Aster71.Contact Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem SeedVolumeBox0 : Tilt.volume 251 109 25 49 50 314 132078 (186*178315-0) = 94000611933750 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox1 : Tilt.volume 251 109 26 48 52 314 132078 (186*178315-0) = 96700290792060 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox2 : Tilt.volume 251 109 25 48 50 314 132078 (186*178315-0) = 93941437169238 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox3 : Tilt.volume 251 109 26 47 53 314 132078 (186*178315-0) = 97723623956250 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox4 : Tilt.volume 251 109 26 47 52 314 132078 (186*178315-0) = 96544853064420 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox5 : Tilt.volume 251 109 27 46 54 314 132078 (186*178315-0) = 98588615807400 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox6 : Tilt.volume 251 109 26 46 53 314 132078 (186*178315-0) = 97486834956390 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox7 : Tilt.volume 251 109 27 45 55 314 132078 (186*178315-0) = 99203378156394 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox8 : Tilt.volume 251 109 27 45 54 314 132078 (186*178315-0) = 98259350020458 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox9 : Tilt.volume 251 109 30 44 61 314 132078 (186*178315-0) = 102747901007340 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox10 : Tilt.volume 251 109 27 44 55 314 132078 (186*178315-0) = 98770396831626 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeRun0 : volume 251 109 cutSeed0 314 132078 (186*178315-0) = 94000611933750 := by
  rw [cutSeed0,volumeBase,SeedVolumeBox0]

theorem SeedVolumeRun1 : volume 251 109 cutSeed1 314 132078 (186*178315-0) = 96759465556572 := by
  exact volumeSolve cutSeed0 cutSeed1 26 48 52 25 50
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedVolumeRun0 SeedVolumeBox1 SeedVolumeBox2 (by decide +kernel)

theorem SeedVolumeRun2 : volume 251 109 cutSeed2 314 132078 (186*178315-0) = 97938236448402 := by
  exact volumeSolve cutSeed1 cutSeed2 26 47 53 26 52
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedVolumeRun1 SeedVolumeBox3 SeedVolumeBox4 (by decide +kernel)

theorem SeedVolumeRun3 : volume 251 109 cutSeed3 314 132078 (186*178315-0) = 99040017299412 := by
  exact volumeSolve cutSeed2 cutSeed3 27 46 54 26 53
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedVolumeRun2 SeedVolumeBox5 SeedVolumeBox6 (by decide +kernel)

theorem SeedVolumeRun4 : volume 251 109 cutSeed4 314 132078 (186*178315-0) = 99984045435348 := by
  exact volumeSolve cutSeed3 cutSeed4 27 45 55 27 54
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedVolumeRun3 SeedVolumeBox7 SeedVolumeBox8 (by decide +kernel)

theorem SeedVolume : volume 251 109 cutSeed 314 132078 (186*178315-0) = 103961549611062 := by
  exact volumeSolve cutSeed4 cutSeed 30 44 61 27 55
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedVolumeRun4 SeedVolumeBox9 SeedVolumeBox10 (by decide +kernel)

theorem SeedFee186Box0 : Tilt.bill 251 109 25 49 50 314 186 = 359076253 := by
  have hg : Guards 251 109 25 49 50 46 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 25 49 50 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=359076253) (C:=34481010) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-46 = 314 from rfl] at hbill
  exact hbill

theorem SeedFee186Box1 : Tilt.bill 251 109 26 48 52 314 186 = 369198521 := by
  have hg : Guards 251 109 26 48 52 46 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 26 48 52 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=369198521) (C:=26567350) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-46 = 314 from rfl] at hbill
  exact hbill

theorem SeedFee186Box2 : Tilt.bill 251 109 25 48 50 314 186 = 358851383 := by
  have hg : Guards 251 109 25 48 50 46 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 25 48 50 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=358851383) (C:=33922760) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-46 = 314 from rfl] at hbill
  exact hbill

theorem SeedFee186Box3 : Tilt.bill 251 109 26 47 53 314 186 = 373039861 := by
  have hg : Guards 251 109 26 47 53 46 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 26 47 53 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=373039861) (C:=21673735) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-46 = 314 from rfl] at hbill
  exact hbill

theorem SeedFee186Box4 : Tilt.bill 251 109 26 47 52 314 186 = 368609521 := by
  have hg : Guards 251 109 26 47 52 46 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 26 47 52 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=368609521) (C:=26104075) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-46 = 314 from rfl] at hbill
  exact hbill

theorem SeedFee186Box5 : Tilt.bill 251 109 27 46 54 314 186 = 376291788 := by
  have hg : Guards 251 109 27 46 54 46 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 27 46 54 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=376291788) (C:=19552595) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-46 = 314 from rfl] at hbill
  exact hbill

theorem SeedFee186Box6 : Tilt.bill 251 109 26 46 53 314 186 = 372146143 := by
  have hg : Guards 251 109 26 46 53 46 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 26 46 53 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=372146143) (C:=21206365) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-46 = 314 from rfl] at hbill
  exact hbill

theorem SeedFee186Box7 : Tilt.bill 251 109 27 45 55 360 186 = 379378690 + Hinge.correction 251 109 45 186 := by
  have hg : Guards 251 109 27 45 55 0 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 27 45 55 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=379378690) (C:=15523302) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-0 = 360 from rfl] at hbill
  exact hbill


theorem SeedFee186Box8 : Tilt.bill 251 109 27 45 54 360 186 = 375820952 + Hinge.correction 251 109 45 186 := by
  have hg : Guards 251 109 27 45 54 0 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 27 45 54 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=375820952) (C:=19081040) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-0 = 360 from rfl] at hbill
  exact hbill


theorem SeedFee186Box9 : Tilt.bill 251 109 30 44 61 360 186 = 392827678 + Hinge.correction 251 109 44 186 := by
  have hg : Guards 251 109 30 44 61 0 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 30 44 61 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=392827678) (C:=4869393) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-0 = 360 from rfl] at hbill
  exact hbill


theorem SeedFee186Box10 : Tilt.bill 251 109 27 44 55 360 186 = 377755640 + Hinge.correction 251 109 44 186 := by
  have hg : Guards 251 109 27 44 55 0 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 27 44 55 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=377755640) (C:=15047472) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-0 = 360 from rfl] at hbill
  exact hbill


theorem SeedFee186Run0 : bill 251 109 cutSeed0 314 186 = 359076253 := by
  rw [cutSeed0,billBase,SeedFee186Box0]

theorem SeedFee186Run1 : bill 251 109 cutSeed1 314 186 = 369423391 := by
  exact billSolve cutSeed0 cutSeed1 26 48 52 25 50
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedFee186Run0 SeedFee186Box1 SeedFee186Box2 (by decide +kernel)

theorem SeedFee186Run2 : bill 251 109 cutSeed2 314 186 = 373853731 := by
  exact billSolve cutSeed1 cutSeed2 26 47 53 26 52
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedFee186Run1 SeedFee186Box3 SeedFee186Box4 (by decide +kernel)

theorem SeedFee186Run3 : bill 251 109 cutSeed3 314 186 = 377999376 := by
  exact billSolve cutSeed2 cutSeed3 27 46 54 26 53
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedFee186Run2 SeedFee186Box5 SeedFee186Box6 (by decide +kernel)

theorem SeedFee186Run4 : bill 251 109 cutSeed4 314 186 = 381557114 := by
  exact adjustSolve cutSeed3 cutSeed4 27 45 55 27 54
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=251) (w:=109) (y:=46) (m:=186)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ 
    SeedFee186Run3 SeedFee186Box7 SeedFee186Box8 (by decide +kernel)

theorem SeedFee186 : bill 251 109 cutSeed 314 186 = 396629152 := by
  exact adjustSolve cutSeed4 cutSeed 30 44 61 27 55
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=251) (w:=109) (y:=46) (m:=186)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ 
    SeedFee186Run4 SeedFee186Box9 SeedFee186Box10 (by decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Stair
open Aster71.Contact Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem LeftVolumeBox0 : Tilt.volume 198 87 20 39 40 249 132078 (147*178315-0) = 30552434243700 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox1 : Tilt.volume 198 87 21 38 42 249 132078 (147*178315-0) = 31587387787749 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox2 : Tilt.volume 198 87 20 38 40 249 132078 (147*178315-0) = 30522007633611 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox3 : Tilt.volume 198 87 21 37 43 249 132078 (147*178315-0) = 31941706493235 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox4 : Tilt.volume 198 87 21 37 42 249 132078 (147*178315-0) = 31506628902819 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox5 : Tilt.volume 198 87 22 36 44 249 132078 (147*178315-0) = 32214680296611 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox6 : Tilt.volume 198 87 21 36 43 249 132078 (147*178315-0) = 31816658066046 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox7 : Tilt.volume 198 87 22 35 45 249 132078 (147*178315-0) = 32361747633561 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox8 : Tilt.volume 198 87 22 35 44 249 132078 (147*178315-0) = 32038360087443 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox9 : Tilt.volume 198 87 24 34 49 249 132078 (147*178315-0) = 33045432460704 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox10 : Tilt.volume 198 87 22 34 45 249 132078 (147*178315-0) = 32127083274993 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeRun0 : volume 198 87 cutLeft0 249 132078 (147*178315-0) = 30552434243700 := by
  rw [cutLeft0,volumeBase,LeftVolumeBox0]

theorem LeftVolumeRun1 : volume 198 87 cutLeft1 249 132078 (147*178315-0) = 31617814397838 := by
  exact volumeSolve cutLeft0 cutLeft1 21 38 42 20 40
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftVolumeRun0 LeftVolumeBox1 LeftVolumeBox2 (by decide +kernel)

theorem LeftVolumeRun2 : volume 198 87 cutLeft2 249 132078 (147*178315-0) = 32052891988254 := by
  exact volumeSolve cutLeft1 cutLeft2 21 37 43 21 42
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftVolumeRun1 LeftVolumeBox3 LeftVolumeBox4 (by decide +kernel)

theorem LeftVolumeRun3 : volume 198 87 cutLeft3 249 132078 (147*178315-0) = 32450914218819 := by
  exact volumeSolve cutLeft2 cutLeft3 22 36 44 21 43
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftVolumeRun2 LeftVolumeBox5 LeftVolumeBox6 (by decide +kernel)

theorem LeftVolumeRun4 : volume 198 87 cutLeft4 249 132078 (147*178315-0) = 32774301764937 := by
  exact volumeSolve cutLeft3 cutLeft4 22 35 45 22 44
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftVolumeRun3 LeftVolumeBox7 LeftVolumeBox8 (by decide +kernel)

theorem LeftVolume : volume 198 87 cutLeft 249 132078 (147*178315-0) = 33692650950648 := by
  exact volumeSolve cutLeft4 cutLeft 24 34 49 22 45
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftVolumeRun4 LeftVolumeBox9 LeftVolumeBox10 (by decide +kernel)

theorem LeftFee147Box0 : Tilt.bill 198 87 20 39 40 249 147 = 116912667 := by
  have hg : Guards 198 87 20 39 40 36 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 20 39 40 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=116912667) (C:=10886365) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-36 = 249 from rfl] at hbill
  exact hbill

theorem LeftFee147Box1 : Tilt.bill 198 87 21 38 42 249 147 = 120798383 := by
  have hg : Guards 198 87 21 38 42 36 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 21 38 42 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=120798383) (C:=7817654) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-36 = 249 from rfl] at hbill
  exact hbill

theorem LeftFee147Box2 : Tilt.bill 198 87 20 38 40 249 147 = 116796942 := by
  have hg : Guards 198 87 20 38 40 36 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 20 38 40 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=116796942) (C:=10658065) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-36 = 249 from rfl] at hbill
  exact hbill

theorem LeftFee147Box3 : Tilt.bill 198 87 21 37 43 249 147 = 122130947 := by
  have hg : Guards 198 87 21 37 43 36 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 21 37 43 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=122130947) (C:=5998292) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-36 = 249 from rfl] at hbill
  exact hbill

theorem LeftFee147Box4 : Tilt.bill 198 87 21 37 42 249 147 = 120492353 := by
  have hg : Guards 198 87 21 37 42 36 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 21 37 42 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=120492353) (C:=7636886) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-36 = 249 from rfl] at hbill
  exact hbill

theorem LeftFee147Box5 : Tilt.bill 198 87 22 36 44 249 147 = 123160577 := by
  have hg : Guards 198 87 22 36 44 36 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 22 36 44 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=123160577) (C:=5229229) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-36 = 249 from rfl] at hbill
  exact hbill

theorem LeftFee147Box6 : Tilt.bill 198 87 21 36 43 249 147 = 121659406 := by
  have hg : Guards 198 87 21 36 43 36 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 21 36 43 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=121659406) (C:=5815508) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-36 = 249 from rfl] at hbill
  exact hbill

theorem LeftFee147Box7 : Tilt.bill 198 87 22 35 45 285 147 = 123978787 + Hinge.correction 198 87 35 147 := by
  have hg : Guards 198 87 22 35 45 0 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 22 35 45 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=123978787) (C:=3822060) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-0 = 285 from rfl] at hbill
  exact hbill


theorem LeftFee147Box8 : Tilt.bill 198 87 22 35 44 285 147 = 122756474 + Hinge.correction 198 87 35 147 := by
  have hg : Guards 198 87 22 35 44 0 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 22 35 44 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=122756474) (C:=5044373) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-0 = 285 from rfl] at hbill
  exact hbill


theorem LeftFee147Box9 : Tilt.bill 198 87 24 34 49 285 147 = 126589372 + Hinge.correction 198 87 34 147 := by
  have hg : Guards 198 87 24 34 49 0 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 24 34 49 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=126589372) (C:=1354780) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-0 = 285 from rfl] at hbill
  exact hbill


theorem LeftFee147Box10 : Tilt.bill 198 87 22 34 45 285 147 = 123100954 + Hinge.correction 198 87 34 147 := by
  have hg : Guards 198 87 22 34 45 0 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 22 34 45 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=123100954) (C:=3635076) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-0 = 285 from rfl] at hbill
  exact hbill


theorem LeftFee147Run0 : bill 198 87 cutLeft0 249 147 = 116912667 := by
  rw [cutLeft0,billBase,LeftFee147Box0]

theorem LeftFee147Run1 : bill 198 87 cutLeft1 249 147 = 120914108 := by
  exact billSolve cutLeft0 cutLeft1 21 38 42 20 40
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftFee147Run0 LeftFee147Box1 LeftFee147Box2 (by decide +kernel)

theorem LeftFee147Run2 : bill 198 87 cutLeft2 249 147 = 122552702 := by
  exact billSolve cutLeft1 cutLeft2 21 37 43 21 42
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftFee147Run1 LeftFee147Box3 LeftFee147Box4 (by decide +kernel)

theorem LeftFee147Run3 : bill 198 87 cutLeft3 249 147 = 124053873 := by
  exact billSolve cutLeft2 cutLeft3 22 36 44 21 43
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftFee147Run2 LeftFee147Box5 LeftFee147Box6 (by decide +kernel)

theorem LeftFee147Run4 : bill 198 87 cutLeft4 249 147 = 125276186 := by
  exact adjustSolve cutLeft3 cutLeft4 22 35 45 22 44
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=198) (w:=87) (y:=36) (m:=147)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ 
    LeftFee147Run3 LeftFee147Box7 LeftFee147Box8 (by decide +kernel)

theorem LeftFee147 : bill 198 87 cutLeft 249 147 = 128764604 := by
  exact adjustSolve cutLeft4 cutLeft 24 34 49 22 45
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=198) (w:=87) (y:=36) (m:=147)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ 
    LeftFee147Run4 LeftFee147Box9 LeftFee147Box10 (by decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Stair
open Aster71.Contact Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem RightVolumeBox0 : Tilt.volume 197 84 19 38 38 247 132078 (147*178315-132078) = 27391334983566 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox1 : Tilt.volume 197 84 20 37 40 247 132078 (147*178315-132078) = 28442254319340 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox2 : Tilt.volume 197 84 19 37 38 247 132078 (147*178315-132078) = 27376874165202 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox3 : Tilt.volume 197 84 20 36 41 247 132078 (147*178315-132078) = 28815734880612 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox4 : Tilt.volume 197 84 20 36 40 247 132078 (147*178315-132078) = 28380657290196 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox5 : Tilt.volume 197 84 21 35 42 247 132078 (147*178315-132078) = 29111068188771 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox6 : Tilt.volume 197 84 20 35 41 247 132078 (147*178315-132078) = 28713045958206 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox7 : Tilt.volume 197 84 21 34 43 247 132078 (147*178315-132078) = 29283694528593 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox8 : Tilt.volume 197 84 21 34 42 247 132078 (147*178315-132078) = 28960306982475 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox9 : Tilt.volume 197 84 23 33 47 247 132078 (147*178315-132078) = 29996139909084 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox10 : Tilt.volume 197 84 21 33 43 247 132078 (147*178315-132078) = 29077790723373 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeRun0 : volume 197 84 cutRight0 247 132078 (147*178315-132078) = 27391334983566 := by
  rw [cutRight0,volumeBase,RightVolumeBox0]

theorem RightVolumeRun1 : volume 197 84 cutRight1 247 132078 (147*178315-132078) = 28456715137704 := by
  exact volumeSolve cutRight0 cutRight1 20 37 40 19 38
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightVolumeRun0 RightVolumeBox1 RightVolumeBox2 (by decide +kernel)

theorem RightVolumeRun2 : volume 197 84 cutRight2 247 132078 (147*178315-132078) = 28891792728120 := by
  exact volumeSolve cutRight1 cutRight2 20 36 41 20 40
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightVolumeRun1 RightVolumeBox3 RightVolumeBox4 (by decide +kernel)

theorem RightVolumeRun3 : volume 197 84 cutRight3 247 132078 (147*178315-132078) = 29289814958685 := by
  exact volumeSolve cutRight2 cutRight3 21 35 42 20 41
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightVolumeRun2 RightVolumeBox5 RightVolumeBox6 (by decide +kernel)

theorem RightVolumeRun4 : volume 197 84 cutRight4 247 132078 (147*178315-132078) = 29613202504803 := by
  exact volumeSolve cutRight3 cutRight4 21 34 43 21 42
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightVolumeRun3 RightVolumeBox7 RightVolumeBox8 (by decide +kernel)

theorem RightVolume : volume 197 84 cutRight 247 132078 (147*178315-132078) = 30531551690514 := by
  exact volumeSolve cutRight4 cutRight 23 33 47 21 43
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightVolumeRun4 RightVolumeBox9 RightVolumeBox10 (by decide +kernel)

theorem RightFee147Box0 : Tilt.bill 197 84 19 38 38 247 147 = 106126233 := by
  have hg : Guards 197 84 19 38 38 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 19 38 38 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=106126233) (C:=11026050) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box1 : Tilt.bill 197 84 20 37 40 247 147 = 110125415 := by
  have hg : Guards 197 84 20 37 40 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 37 40 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=110125415) (C:=7917224) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box2 : Tilt.bill 197 84 19 37 38 247 147 = 106070493 := by
  have hg : Guards 197 84 19 37 38 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 19 37 38 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=106070493) (C:=10795230) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box3 : Tilt.bill 197 84 20 36 41 247 147 = 111549059 := by
  have hg : Guards 197 84 20 36 41 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 36 41 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=111549059) (C:=6074172) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box4 : Tilt.bill 197 84 20 36 40 247 147 = 109888791 := by
  have hg : Guards 197 84 20 36 40 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 36 40 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=109888791) (C:=7734440) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box5 : Tilt.bill 197 84 21 35 42 247 147 = 112677464 := by
  have hg : Guards 197 84 21 35 42 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 35 42 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=112677464) (C:=5295515) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box6 : Tilt.bill 197 84 20 35 41 247 147 = 111156429 := by
  have hg : Guards 197 84 20 35 41 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 35 41 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=111156429) (C:=5889316) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box7 : Tilt.bill 197 84 21 34 43 247 147 = 113341750 := by
  have hg : Guards 197 84 21 34 43 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 34 43 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=113341750) (C:=3870189) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box8 : Tilt.bill 197 84 21 34 42 247 147 = 112103408 := by
  have hg : Guards 197 84 21 34 42 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 34 42 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=112103408) (C:=5108531) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box9 : Tilt.bill 197 84 23 33 47 281 147 = 116291315 + Hinge.correction 197 84 33 147 := by
  have hg : Guards 197 84 23 33 47 0 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 23 33 47 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=116291315) (C:=1371510) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-0 = 281 from rfl] at hbill
  exact hbill


theorem RightFee147Box10 : Tilt.bill 197 84 21 33 43 281 147 = 112757722 + Hinge.correction 197 84 33 147 := by
  have hg : Guards 197 84 21 33 43 0 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 33 43 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=112757722) (C:=3681021) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-0 = 281 from rfl] at hbill
  exact hbill


theorem RightFee147Run0 : bill 197 84 cutRight0 247 147 = 106126233 := by
  rw [cutRight0,billBase,RightFee147Box0]

theorem RightFee147Run1 : bill 197 84 cutRight1 247 147 = 110181155 := by
  exact billSolve cutRight0 cutRight1 20 37 40 19 38
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee147Run0 RightFee147Box1 RightFee147Box2 (by decide +kernel)

theorem RightFee147Run2 : bill 197 84 cutRight2 247 147 = 111841423 := by
  exact billSolve cutRight1 cutRight2 20 36 41 20 40
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee147Run1 RightFee147Box3 RightFee147Box4 (by decide +kernel)

theorem RightFee147Run3 : bill 197 84 cutRight3 247 147 = 113362458 := by
  exact billSolve cutRight2 cutRight3 21 35 42 20 41
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee147Run2 RightFee147Box5 RightFee147Box6 (by decide +kernel)

theorem RightFee147Run4 : bill 197 84 cutRight4 247 147 = 114600800 := by
  exact billSolve cutRight3 cutRight4 21 34 43 21 42
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee147Run3 RightFee147Box7 RightFee147Box8 (by decide +kernel)

theorem RightFee147 : bill 197 84 cutRight 247 147 = 118134393 := by
  exact adjustSolve cutRight4 cutRight 23 33 47 21 43
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=197) (w:=84) (y:=34) (m:=147)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ 
    RightFee147Run4 RightFee147Box9 RightFee147Box10 (by decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Stair
open Aster71.Contact Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem RightFee143Box0 : Tilt.bill 197 84 19 38 38 247 143 = 99247738 := by
  have hg : Guards 197 84 19 38 38 34 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 19 38 38 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=99247738) (C:=10301340) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee143Box1 : Tilt.bill 197 84 20 37 40 247 143 = 102981894 := by
  have hg : Guards 197 84 20 37 40 34 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 37 40 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=102981894) (C:=7399684) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee143Box2 : Tilt.bill 197 84 19 37 38 247 143 = 99195724 := by
  have hg : Guards 197 84 19 37 38 34 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 19 37 38 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=99195724) (C:=10085664) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee143Box3 : Tilt.bill 197 84 20 36 41 247 143 = 104311822 := by
  have hg : Guards 197 84 20 36 41 34 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 36 41 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=104311822) (C:=5678112) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee143Box4 : Tilt.bill 197 84 20 36 40 247 143 = 102761106 := by
  have hg : Guards 197 84 20 36 40 34 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 36 40 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=102761106) (C:=7228828) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee143Box5 : Tilt.bill 197 84 21 35 42 247 143 = 105366579 := by
  have hg : Guards 197 84 21 35 42 34 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 35 42 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=105366579) (C:=4951313) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee143Box6 : Tilt.bill 197 84 20 35 41 247 143 = 103945554 := by
  have hg : Guards 197 84 20 35 41 34 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 35 41 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=103945554) (C:=5505296) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee143Box7 : Tilt.bill 197 84 21 34 43 247 143 = 105988341 := by
  have hg : Guards 197 84 21 34 43 34 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 34 43 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=105988341) (C:=3619311) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee143Box8 : Tilt.bill 197 84 21 34 42 247 143 = 104831171 := by
  have hg : Guards 197 84 21 34 42 34 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 34 42 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=104831171) (C:=4776481) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee143Box9 : Tilt.bill 197 84 23 33 47 281 143 = 108725996 + Hinge.correction 197 84 33 143 := by
  have hg : Guards 197 84 23 33 47 0 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 23 33 47 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=108725996) (C:=1283712) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-0 = 281 from rfl] at hbill
  exact hbill


theorem RightFee143Box10 : Tilt.bill 197 84 21 33 43 281 143 = 105422139 + Hinge.correction 197 84 33 143 := by
  have hg : Guards 197 84 21 33 43 0 143 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 33 43 143 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=105422139) (C:=3442407) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-0 = 281 from rfl] at hbill
  exact hbill


theorem RightFee143Run0 : bill 197 84 cutRight0 247 143 = 99247738 := by
  rw [cutRight0,billBase,RightFee143Box0]

theorem RightFee143Run1 : bill 197 84 cutRight1 247 143 = 103033908 := by
  exact billSolve cutRight0 cutRight1 20 37 40 19 38
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee143Run0 RightFee143Box1 RightFee143Box2 (by decide +kernel)

theorem RightFee143Run2 : bill 197 84 cutRight2 247 143 = 104584624 := by
  exact billSolve cutRight1 cutRight2 20 36 41 20 40
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee143Run1 RightFee143Box3 RightFee143Box4 (by decide +kernel)

theorem RightFee143Run3 : bill 197 84 cutRight3 247 143 = 106005649 := by
  exact billSolve cutRight2 cutRight3 21 35 42 20 41
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee143Run2 RightFee143Box5 RightFee143Box6 (by decide +kernel)

theorem RightFee143Run4 : bill 197 84 cutRight4 247 143 = 107162819 := by
  exact billSolve cutRight3 cutRight4 21 34 43 21 42
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee143Run3 RightFee143Box7 RightFee143Box8 (by decide +kernel)

theorem RightFee143 : bill 197 84 cutRight 247 143 = 110466676 := by
  exact adjustSolve cutRight4 cutRight 23 33 47 21 43
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=197) (w:=84) (y:=34) (m:=143)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ 
    RightFee143Run4 RightFee143Box9 RightFee143Box10 (by decide +kernel)

theorem RightFee142Box0 : Tilt.bill 197 84 19 38 38 247 142 = 97567116 := by
  have hg : Guards 197 84 19 38 38 34 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 19 38 38 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=97567116) (C:=10124275) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee142Box1 : Tilt.bill 197 84 20 37 40 247 142 = 101236523 := by
  have hg : Guards 197 84 20 37 40 34 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 37 40 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=101236523) (C:=7273214) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee142Box2 : Tilt.bill 197 84 19 37 38 247 142 = 97516011 := by
  have hg : Guards 197 84 19 37 38 34 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 19 37 38 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=97516011) (C:=9912295) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee142Box3 : Tilt.bill 197 84 20 36 41 247 142 = 102543547 := by
  have hg : Guards 197 84 20 36 41 34 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 36 41 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=102543547) (C:=5581322) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee142Box4 : Tilt.bill 197 84 20 36 40 247 142 = 101019599 := by
  have hg : Guards 197 84 20 36 40 34 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 36 40 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=101019599) (C:=7105270) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee142Box5 : Tilt.bill 197 84 21 35 42 247 142 = 103580297 := by
  have hg : Guards 197 84 21 35 42 34 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 35 42 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=103580297) (C:=4867185) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee142Box6 : Tilt.bill 197 84 20 35 41 247 142 = 102183712 := by
  have hg : Guards 197 84 20 35 41 34 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 35 41 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=102183712) (C:=5411446) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee142Box7 : Tilt.bill 197 84 21 34 43 247 142 = 104191653 := by
  have hg : Guards 197 84 21 34 43 34 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 34 43 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=104191653) (C:=3557989) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee142Box8 : Tilt.bill 197 84 21 34 42 247 142 = 103054321 := by
  have hg : Guards 197 84 21 34 42 34 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 34 42 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=103054321) (C:=4695321) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee142Box9 : Tilt.bill 197 84 23 33 47 281 142 = 106877074 + Hinge.correction 197 84 33 142 := by
  have hg : Guards 197 84 23 33 47 0 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 23 33 47 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=106877074) (C:=1262245) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-0 = 281 from rfl] at hbill
  exact hbill


theorem RightFee142Box10 : Tilt.bill 197 84 21 33 43 281 142 = 103629376 + Hinge.correction 197 84 33 142 := by
  have hg : Guards 197 84 21 33 43 0 142 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 33 43 142 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=103629376) (C:=3384081) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-0 = 281 from rfl] at hbill
  exact hbill


theorem RightFee142Run0 : bill 197 84 cutRight0 247 142 = 97567116 := by
  rw [cutRight0,billBase,RightFee142Box0]

theorem RightFee142Run1 : bill 197 84 cutRight1 247 142 = 101287628 := by
  exact billSolve cutRight0 cutRight1 20 37 40 19 38
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee142Run0 RightFee142Box1 RightFee142Box2 (by decide +kernel)

theorem RightFee142Run2 : bill 197 84 cutRight2 247 142 = 102811576 := by
  exact billSolve cutRight1 cutRight2 20 36 41 20 40
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee142Run1 RightFee142Box3 RightFee142Box4 (by decide +kernel)

theorem RightFee142Run3 : bill 197 84 cutRight3 247 142 = 104208161 := by
  exact billSolve cutRight2 cutRight3 21 35 42 20 41
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee142Run2 RightFee142Box5 RightFee142Box6 (by decide +kernel)

theorem RightFee142Run4 : bill 197 84 cutRight4 247 142 = 105345493 := by
  exact billSolve cutRight3 cutRight4 21 34 43 21 42
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee142Run3 RightFee142Box7 RightFee142Box8 (by decide +kernel)

theorem RightFee142 : bill 197 84 cutRight 247 142 = 108593191 := by
  exact adjustSolve cutRight4 cutRight 23 33 47 21 43
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=197) (w:=84) (y:=34) (m:=142)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ 
    RightFee142Run4 RightFee142Box9 RightFee142Box10 (by decide +kernel)

end Aster71.Bevel.Tilt.Stair
end
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel.Tilt.Stair.Seed7116
open Aster71.Contact Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem room0 : Tilt.volume 275 120 27 54 55 344 132113 (204*178315) = 148978768811582 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem cost0 : Tilt.bill 275 120 27 54 55 344 204 = 568997633 := by
  have hg : Guards 275 120 27 54 55 51 204 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 275 120 27 54 55 204 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=568997633) (C:=52929632) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 275+120-51 = 344 from rfl] at hbill
  exact hbill

def track0 : Cuts := base 27 54 55 (by decide)
theorem stock0 : volume 275 120 track0 344 132113 (204*178315) = 148978768811582 := by rw [track0,volumeBase,room0]
theorem debt0 : bill 275 120 track0 344 204 = 568997633 := by rw [track0,billBase,cost0]

theorem room1 : Tilt.volume 275 120 28 53 57 344 132113 (204*178315) = 152955148126183 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem cost1 : Tilt.bill 275 120 28 53 57 344 204 = 583899268 := by
  have hg : Guards 275 120 28 53 57 51 204 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 275 120 28 53 57 204 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=583899268) (C:=41677878) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 275+120-51 = 344 from rfl] at hbill
  exact hbill

theorem room2 : Tilt.volume 275 120 27 53 55 344 132113 (204*178315) = 148901640456331 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem cost2 : Tilt.bill 275 120 27 53 55 344 204 = 568704447 := by
  have hg : Guards 275 120 27 53 55 51 204 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 275 120 27 53 55 204 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=568704447) (C:=52126632) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 275+120-51 = 344 from rfl] at hbill
  exact hbill

def track1 : Cuts := plus track0 28 53 57 (by decide) (by decide) (by decide) (by decide)
theorem stock1 : volume 275 120 track1 344 132113 (204*178315) = 153032276481434 := by
  exact volumeSolve track0 track1 28 53 57 27 55
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    stock0 room1 room2 (by decide +kernel)
theorem debt1 : bill 275 120 track1 344 204 = 584192454 := by
  exact billSolve track0 track1 28 53 57 27 55
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    debt0 cost1 cost2 (by decide +kernel)

theorem room3 : Tilt.volume 275 120 29 52 58 344 132113 (204*178315) = 154572030013768 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem cost3 : Tilt.bill 275 120 29 52 58 344 204 = 589963615 := by
  have hg : Guards 275 120 29 52 58 51 204 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 275 120 29 52 58 204 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=589963615) (C:=38218299) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 275+120-51 = 344 from rfl] at hbill
  exact hbill

theorem room4 : Tilt.volume 275 120 28 52 57 344 132113 (204*178315) = 152753336607498 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem cost4 : Tilt.bill 275 120 28 52 57 344 204 = 583134143 := by
  have hg : Guards 275 120 28 52 57 51 204 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 275 120 28 52 57 204 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=583134143) (C:=41000003) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 275+120-51 = 344 from rfl] at hbill
  exact hbill

def track2 : Cuts := plus track1 29 52 58 (by decide) (by decide) (by decide) (by decide)
theorem stock2 : volume 275 120 track2 344 132113 (204*178315) = 154850969887704 := by
  exact volumeSolve track1 track2 29 52 58 28 57
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    stock1 room3 room4 (by decide +kernel)
theorem debt2 : bill 275 120 track2 344 204 = 591021926 := by
  exact billSolve track1 track2 29 52 58 28 57
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    debt1 cost3 cost4 (by decide +kernel)

theorem room5 : Tilt.volume 275 120 29 51 59 344 132113 (204*178315) = 155864573508088 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem cost5 : Tilt.bill 275 120 29 51 59 344 204 = 594818588 := by
  have hg : Guards 275 120 29 51 59 51 204 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 275 120 29 51 59 204 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=594818588) (C:=31526000) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 275+120-51 = 344 from rfl] at hbill
  exact hbill

theorem room6 : Tilt.volume 275 120 29 51 58 344 132113 (204*178315) = 154266519979918 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem cost6 : Tilt.bill 275 120 29 51 58 344 204 = 588809609 := by
  have hg : Guards 275 120 29 51 58 51 204 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 275 120 29 51 58 204 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=588809609) (C:=37534979) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 275+120-51 = 344 from rfl] at hbill
  exact hbill

def track3 : Cuts := plus track2 29 51 59 (by decide) (by decide) (by decide) (by decide)
theorem stock3 : volume 275 120 track3 344 132113 (204*178315) = 156449023415874 := by
  exact volumeSolve track2 track3 29 51 59 29 58
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    stock2 room5 room6 (by decide +kernel)
theorem debt3 : bill 275 120 track3 344 204 = 597030905 := by
  exact billSolve track2 track3 29 51 59 29 58
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    debt2 cost5 cost6 (by decide +kernel)

theorem room7 : Tilt.volume 275 120 30 50 60 344 132113 (204*178315) = 156940953461338 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem cost7 : Tilt.bill 275 120 30 50 60 395 204 = 600134268 + Hinge.correction 275 120 50 204 := by
  have hg : Guards 275 120 30 50 60 0 204 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 275 120 30 50 60 204 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=600134268) (C:=28603075) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 275+120-0 = 395 from rfl] at hbill
  exact hbill

theorem room8 : Tilt.volume 275 120 29 50 59 344 132113 (204*178315) = 155442053632093 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem cost8 : Tilt.bill 275 120 29 50 59 395 204 = 594492218 + Hinge.correction 275 120 50 204 := by
  have hg : Guards 275 120 29 50 59 0 204 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 275 120 29 50 59 204 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=594492218) (C:=30837125) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 275+120-0 = 395 from rfl] at hbill
  exact hbill

def track4 : Cuts := plus track3 30 50 60 (by decide) (by decide) (by decide) (by decide)
theorem stock4 : volume 275 120 track4 344 132113 (204*178315) = 157947923245119 := by
  exact volumeSolve track3 track4 30 50 60 29 59
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    stock3 room7 room8 (by decide +kernel)
theorem debt4 : bill 275 120 track4 344 204 = 602672955 := by
  exact adjustSolve track3 track4 30 50 60 29 59
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=275) (w:=120) (y:=51) (m:=204)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩
    debt3 cost7 cost8 (by decide +kernel)

theorem room9 : Tilt.volume 275 120 31 49 62 344 132113 (204*178315) = 158920372454731 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem cost9 : Tilt.bill 275 120 31 49 62 395 204 = 607612114 + Hinge.correction 275 120 49 204 := by
  have hg : Guards 275 120 31 49 62 0 204 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 275 120 31 49 62 204 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=607612114) (C:=21169644) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 275+120-0 = 395 from rfl] at hbill
  exact hbill

theorem room10 : Tilt.volume 275 120 30 49 60 344 132113 (204*178315) = 156387988755008 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem cost10 : Tilt.bill 275 120 30 49 60 395 204 = 598059118 + Hinge.correction 275 120 49 204 := by
  have hg : Guards 275 120 30 49 60 0 204 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 275 120 30 49 60 204 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=598059118) (C:=27908535) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 275+120-0 = 395 from rfl] at hbill
  exact hbill

def track5 : Cuts := plus track4 31 49 62 (by decide) (by decide) (by decide) (by decide)
theorem stock5 : volume 275 120 track5 344 132113 (204*178315) = 160480306944842 := by
  exact volumeSolve track4 track5 31 49 62 30 60
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    stock4 room9 room10 (by decide +kernel)
theorem debt5 : bill 275 120 track5 344 204 = 612225951 := by
  exact adjustSolve track4 track5 31 49 62 30 60
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=275) (w:=120) (y:=51) (m:=204)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩
    debt4 cost9 cost10 (by decide +kernel)

theorem room11 : Tilt.volume 275 120 33 48 67 344 132113 (204*178315) = 162583585555214 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem cost11 : Tilt.bill 275 120 33 48 67 395 204 = 621541317 + Hinge.correction 275 120 48 204 := by
  have hg : Guards 275 120 33 48 67 0 204 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 275 120 33 48 67 204 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=621541317) (C:=8005477) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 275+120-0 = 395 from rfl] at hbill
  exact hbill

theorem room12 : Tilt.volume 275 120 31 48 62 344 132113 (204*178315) = 158190742237270 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem cost12 : Tilt.bill 275 120 31 48 62 395 204 = 604879293 + Hinge.correction 275 120 48 204 := by
  have hg : Guards 275 120 31 48 62 0 204 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 275 120 31 48 62 204 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=604879293) (C:=20593869) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 275+120-0 = 395 from rfl] at hbill
  exact hbill

def track6 : Cuts := plus track5 33 48 67 (by decide) (by decide) (by decide) (by decide)
theorem stock6 : volume 275 120 track6 344 132113 (204*178315) = 164873150262786 := by
  exact volumeSolve track5 track6 33 48 67 31 62
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    stock5 room11 room12 (by decide +kernel)
theorem debt6 : bill 275 120 track6 344 204 = 628887975 := by
  exact adjustSolve track5 track6 33 48 67 31 62
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=275) (w:=120) (y:=51) (m:=204)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩
    debt5 cost11 cost12 (by decide +kernel)

theorem picked [Fintype ι] (pin msg : ι → k) (hn : Fintype.card ι = 262144) :
    ∃ F ∈ vault pin msg 204 275 120 33 132113 (204*178315),F ≠ 0 := by
  have h : 1 ≤ Module.finrank k (vault pin msg 204 275 120 33 132113 (204*178315)) :=
    facetBound (cutFrame:=track6) pin msg hn (by decide)
      debt6 stock6 (by decide +kernel)
  by_contra! he
  have hz : vault pin msg 204 275 120 33 132113 (204*178315) = ⊥ :=
    eq_bot_iff.mpr fun F hF => (Submodule.mem_bot _).mpr (he F hF)
  rw [hz,finrank_bot] at h
  omega
end Aster71.Bevel.Tilt.Stair.Seed7116
end
end
