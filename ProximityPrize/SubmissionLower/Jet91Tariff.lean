import ProximityPrize.SubmissionLower.Jet91Price
import ProximityPrize.SubmissionLower.Jet91PolarBase
import ProximityPrize.SubmissionLower.Solve12Mono
import ProximityPrize.SubmissionLower.Proof07Charts

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Koala6979.Solve12.Tight
noncomputable section
open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore
open Contact83Low48Price (BentCap)
open Part41 (bank chart)
open Proof07 (dot Eligible FitsRoot coverBox coverChart)
open Jet91 (priceZ caps delta)
open Finset

private theorem add_mix (a b : Shape) (c d e f : BentCap) :
    ambientMixZ (a.plus b,0) c d e f = ambientMixZ (a,0) c d e f + ambientMixZ (b,0) c d e f := by
  have he : Polar.vec (a.plus b,0) = Polar.vec (a,0) + Polar.vec (b,0) := by
    simp [Polar.vec,Shape.plus]
  rw [Polar.expand,Polar.expand,Polar.expand,he,Polar.add1]

theorem signed_add (g a b : Shape) :
    signed g (a.plus b) = signed g a + signed g b := by
  simp only [signed]
  split
  · exact add_mix _ _ _ _ _ _
  · let c := caps g a bank
    let d := Jet91.cap
    let f : BentCap := (⟨0,0,0⟩,1)
    let e := (Jet91.graphDown (c 2),0)
    let w := 2*((c 3).v:ℤ)*(c 4).v
    let z := fun x => ambientMixZ (x,0) (bank,0) (d (c 2)) (d (c 3)) (d (c 4)) -
      w * ambientMixZ (x,0) (bank,0) f (delta g,0) e
    change z (a.plus b) = z a + z b
    unfold z
    rw [add_mix,add_mix]
    ring

theorem signed_scale (g a : Shape) (n : ℕ) :
    signed g (a.scale n) = n*signed g a := by
  induction n with
  | zero =>
    have hz := signed_add g (a.scale 0) (a.scale 0)
    rw [show (a.scale 0).plus (a.scale 0) = a.scale 0 by simp [Shape.scale,Shape.plus]] at hz
    simp only [Nat.cast_zero,zero_mul]
    omega
  | succ n ih =>
    rw [show a.scale (n+1) = (a.scale n).plus a by simp [Shape.scale,Shape.plus,Nat.succ_mul],
      signed_add,ih,Nat.cast_succ,add_mul,one_mul]

def mx (a:Shape) := 2*a.b+a.t-a.j
def my (a:Shape) := a.j-3*a.t
def mz (a:Shape) := 2*a.t

def u0 : Shape := ⟨1,0,0⟩
def u1 : Shape := ⟨1,2,0⟩
def u2 : Shape := ⟨1,3,1⟩

def blend (a:Shape) (f:Shape → ℕ) := mx a*f u0 + my a*f u1 + mz a*f u2

def Three (P:Shape → Prop):= P u0 ∧ P u1 ∧ P u2

theorem blend_mono {f g : Shape → ℕ} (a : Shape) (h:Three (fun x => f x ≤ g x)) :
    blend a f ≤ blend a g :=
  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h.1) (Nat.mul_le_mul_left _ h.2.1))
    (Nat.mul_le_mul_left _ h.2.2)

theorem blend_plus (a:Shape) (f g : Shape → ℕ) :
    blend a (fun x => f x + g x) = blend a f + blend a g := by
  simp only [blend,mul_add];omega

theorem blend_scale (a:Shape) (f:Shape → ℕ) (n:ℕ) :
    blend a (fun x => n*f x) = n*blend a f := by
  unfold blend
  ring

private theorem comb {a:Shape} (ha : Polar.Wide a) :
    ((u0.scale (mx a)).plus (u1.scale (my a))).plus (u2.scale (mz a)) = a.scale 2 := by
  unfold Polar.Wide at ha
  simp only [Shape.scale,Shape.plus,u0,u1,u2,mx,my,mz,mul_one,mul_zero]
  congr 1 <;> omega

theorem blend_dot {a:Shape} (ha : Polar.Wide a) (v:Shape) :
    blend a (dot v) = 2*dot v a := by
  have he := congrArg (dot v) (comb ha)
  simp only [dot,Shape.plus,Shape.scale] at he
  unfold blend dot
  linear_combination he

theorem signed_le {a:Shape} (ha : Polar.Wide a) (g:Shape) :
    2*(signed g a).toNat ≤ blend a (fun x => (signed g x).toNat) := by
  have he := congrArg (signed g) (comb ha)
  simp only [signed_add,signed_scale,Nat.cast_ofNat] at he
  have hh (n : ℕ) (z : ℤ) : (n : ℤ)*z ≤ ((n*z.toNat:ℕ):ℤ) := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
  have hc := add_le_add (add_le_add (hh (mx a) (signed g u0)) (hh (my a) (signed g u1)))
    (hh (mz a) (signed g u2))
  rw [he] at hc
  dsimp only [blend]
  omega

def price (g a : Shape) : ℕ :=
  if g.t < 2 then Proof08.naturalCost g a bank else (Jet91.priceZ (delta g) (caps g a bank)).toNat

theorem price_eq (g a : Shape) : price g a = (signed g a).toNat := by
  unfold price signed
  split
  · rw [←Proof08.naturalCost_eq]
    rfl
  · rfl

def fast (g a:Shape):ℕ:=
  if 1≤g.t ∧ g.j≤g.b ∧ 3*g.t+3≤g.j then fastPrice g a else price g a

theorem fast_eq (g a : Shape) : fast g a = price g a := by
  unfold fast
  split
  · rename_i h
    rw [price_eq,fastPrice_eq g a h.1 h.2.1 h.2.2]
  · rfl

def bound (r:Shape) (b j : ℕ) (a:Shape) :=
  max (fast (chart ⟨b+1,j+1,1⟩) a)
    (fast (chart ⟨b,j,min r.t (j/3)⟩) a)

def item (r x a:Shape) := sInf {c : ℕ | ∃ b j : ℕ, x.b≤b ∧ x.j≤j ∧ c=blend a (bound r b j)}

theorem below {r x a:Shape} {b j : ℕ} (hb:x.b ≤ b) (hj:x.j ≤ j) :
    item r x a ≤ blend a (bound r b j) :=
  Nat.sInf_le ⟨b,j,hb,hj,rfl⟩

def PairCheck (r v a:Shape):Prop:=
  ∀ x,Eligible r x → item r x a ≤ 2*dot v a ∧
    ∀ y,Eligible r y → x.b+y.b ≤ r.b → x.j+y.j ≤ r.j → y.b + 3*y.j ≤ x.b + 3*x.j →
      (r.j-x.j)*item r y a ≤ y.j*(2*dot v a-item r x a)


def Packing (r v:Shape):Prop:=∀ {a : Shape}, Polar.Wide a → PairCheck r v a

section
variable {α:Type*} {r v a:Shape}
variable (A:Finset α) (x:α → Shape)
theorem pair_sum (h:FitsRoot A x r) (hc:PairCheck r v a) :
    (∑ i ∈ A,item r (x i) a) ≤ 2*dot v a:=by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hn
  · simp
  obtain ⟨z,hz,hmax⟩:=A.exists_max_image (fun i => (x i).b + 3*(x i).j) hn
  obtain ⟨h1,h2⟩:=hc _ (h.valid z hz)
  have hb:=h.b
  have hj:=h.j
  rw [← add_sum_erase _ _ hz] at hb hj ⊢
  let B:=A.erase z
  have hs:B ⊆ A:=erase_subset _ _
  have rest: (∑ i ∈ B,(x i).j) ≤ r.j-(x z).j:=by unfold B; omega
  have gain: (∑ i ∈ B,item r (x i) a) ≤ 2*dot v a - item r (x z) a:=by
    rcases B.eq_empty_or_nonempty with he | ⟨u,hu⟩
    · rw [he,sum_empty]
      exact Nat.zero_le _
    have pos:0 < r.j-(x z).j:=
      lt_of_lt_of_le (by decide:0 < 2)
        ((h.valid u (hs hu)).2.2.1.trans
          ((single_le_sum (f:=fun i => (x i).j) (fun _ _ => Nat.zero_le _) hu).trans rest))
    refine Nat.le_of_mul_le_mul_left ?_ pos
    refine le_trans ?_ (Nat.mul_le_mul_right (2*dot v a - item r (x z) a) rest)
    rw [mul_sum,sum_mul]
    apply sum_le_sum
    intro i hi
    exact h2 _ (h.valid i (hs hi))
      ((Nat.add_le_add_left (single_le_sum (f:=fun j => (x j).b)
        (fun _ _ => Nat.zero_le _) hi) _).trans hb)
      ((Nat.add_le_add_left (single_le_sum (f:=fun j => (x j).j)
        (fun _ _ => Nat.zero_le _) hi) _).trans hj)
      (hmax i (hs hi))
  unfold B at gain
  omega


end

def rate (t a:Shape):=if a.t = 1 then t.t else if a.j = 2 then t.j else t.b

abbrev Ray := Polar.Wide

def Front (r v t:Shape) (b i j:ℕ):Prop:=
  ∀ x,Eligible r x → x.b ≤ b → i ≤ x.j → x.j ≤ j → ∀ a,Ray a →
    item r x a + (r.j-x.j)*blend a (rate t) ≤ 2*dot v a

def Back (r t:Shape) (b i j:ℕ):Prop:=
  ∀ x,Eligible r x → x.b ≤ b → i ≤ x.j → x.j ≤ j → ∀ a,Ray a →
    item r x a ≤ x.j*blend a (rate t)

variable {r x y a v t:Shape} {b i j k u w l:ℕ}

theorem front (test:Three (fun a => bound r b j a + (r.j-i)*rate t a ≤ dot v a)) :
    Front r v t b i j:=by
  intro x hx hb hi hj a ha
  have hh := blend_mono (f:=fun a => bound r b j a + (r.j-i)*rate t a) (g:=dot v) a test
  rw [blend_plus _ (bound r b j) (fun a => (r.j-i)*rate t a),blend_scale _ (rate t),
    blend_dot ha] at hh
  exact (Nat.add_le_add (below hb hj)
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hi r.j))).trans hh

theorem back (test:Three (fun a => bound r b j a ≤ i*rate t a)) :
    Back r t b i j:=by
  intro x hx hb hi hj a ha
  have hh := blend_mono (f:=bound r b j) (g:=fun a => i*rate t a) a test
  rw [blend_scale _ (rate t)] at hh
  exact (below hb hj).trans (hh.trans (Nat.mul_le_mul_right _ hi))

theorem first (test:Three (fun a => bound r b j a ≤ dot v a))
    (hb:x.b ≤ b) (hj:x.j ≤ j) (ha:Ray a) :
    item r x a ≤ 2*dot v a:=by
  have hh := blend_mono (f:=bound r b j) (g:=dot v) a test
  rw [blend_dot ha] at hh
  exact (below hb hj).trans hh

theorem Front.join (k:ℕ) (h:Front r v t b i k) (g:Front r v t b (k+1) j) :
    Front r v t b i j:=by
  intro x hx hb hi hj
  rcases le_or_gt x.j k with hl | hl
  · exact h x hx hb hi hl
  · exact g x hx hb hl hj

theorem Back.join (k:ℕ) (h:Back r t b i k) (g:Back r t b (k+1) j) :
    Back r t b i j:=by
  intro x hx hb hi hj
  rcases le_or_gt x.j k with hl | hl
  · exact h x hx hb hi hl
  · exact g x hx hb hl hj

theorem pair (h:Front r v t b i j) (g:Back r t u 2 k)
    (hx:Eligible r x) (hy:Eligible r y) (ha:Ray a)
    (hxb:x.b ≤ b) (hxi:i ≤ x.j) (hxj:x.j ≤ j)
    (hyb:y.b ≤ u) (hyj:y.j ≤ k) :
    (r.j-x.j)*item r y a ≤ y.j*(2*dot v a-item r x a):=by
  have h₁:=h x hx hxb hxi hxj a ha
  have h₂:=g y hy hyb hy.2.2.1 hyj a ha
  calc
    _ ≤ (r.j-x.j)*(y.j*blend a (rate t)):=Nat.mul_le_mul_left _ h₂
    _ = y.j*((r.j-x.j)*blend a (rate t)):=mul_left_comm _ _ _
    _ ≤ _:=Nat.mul_le_mul_left _ (by omega)


end
end Koala6979.Solve12.Tight
