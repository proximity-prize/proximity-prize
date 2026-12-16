import ProximityPrize.SubmissionLower.Blend88

/-! A charge on a distinguished factor also decreases the residual shape.
Optimize the net cost on a whole interval, allowing for the clipping of b. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
namespace Koala6979.Proof07
noncomputable section
open Finset
open K1 (K)
open K1_13 (Shape InBox Geom embed)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Subcase2b (GenJets)
open Koala6978.Jet4.Subcase2bCore
open Part41
open Part19 (Messages6979)
open scoped Classical BigOperators
local instance:Fact (Nat.Prime K1.p):= ⟨Koala6978.Jet4.AlgGeo.k1_p_prime⟩
local instance:CharP Geom K1.p:=charP_of_injective_ringHom embed.injective K1.p
local instance:CharP (Polynomial Geom) K1.p:=
  charP_of_injective_ringHom (Polynomial.C_injective (R:=Geom)) K1.p
local instance:CharP GenericField K1.p:=
  charP_of_injective_ringHom (IsFractionRing.injective (Polynomial Geom) GenericField) K1.p
local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

open Pass86
namespace Retained
variable {w:Word} {Γ:Finset K} {s:Scalar} {hm:Messages6979 w Γ s}
variable {D:Retained hm} {J:Columns} {W H:GenJets} {n:ℕ} {a:ℕ → GenJets}

open Part41.Slices88
open Solve12 (Budget88 rent88)

def edge88 (c w l a b:ℕ):ℕ:=
  Nat.max (c*max a l) (c*max b l - w*(b-a))

theorem edge88_aux (c w l:ℕ) {a b d:ℕ} (h:a≤d) (e:d≤b) :
    c*max d l + w*a ≤ edge88 c w l a b + w*d:=by
  have h1:=Nat.le_max_left (c*max a l) (c*max b l - w*(b-a))
  have h2:=Nat.le_max_right (c*max a l) (c*max b l - w*(b-a))
  change c*max a l ≤ edge88 c w l a b at h1
  change c*max b l - w*(b-a) ≤ edge88 c w l a b at h2
  have ha:=Nat.mul_le_mul_left c (le_max_left a l)
  have hc:=Nat.mul_le_mul_left c (le_max_right a l)
  have hb:=Nat.mul_le_mul_left c (le_max_left b l)
  have hd:=Nat.mul_le_mul_left w h
  rcases le_total d l with hp|hp
  · rw [max_eq_right hp];omega
  rw [max_eq_left hp]
  rcases le_total c w with hw|hw
  · have := Nat.mul_le_mul_right (d-a) hw
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at this
    have := Nat.mul_le_mul_left c h
    omega
  have hz:=Nat.mul_le_mul_right (b-d) hw
  rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at hz
  rw [Nat.mul_sub_left_distrib] at h2
  have := Nat.mul_le_mul_left c e
  have := Nat.mul_le_mul_left w e
  omega

def net88 (q l:ℕ) (g v x y:Shape):ℕ:=
  edge88 (q*g.b) v.b l x.b y.b + q*g.j*y.j + edge88 (q*g.t) v.t 0 x.t y.t

theorem netAux (q l:ℕ) (g v:Shape) {x z y:Shape} (hx:InBox x z) (hy:InBox z y) :
    q*dot g ⟨max z.b l,z.j,z.t⟩ + dot v x ≤ net88 q l g v x y + dot v z:=by
  have hb:=edge88_aux (q*g.b) v.b l hx.1 hy.1
  have ht:=edge88_aux (q*g.t) v.t 0 hx.2.2 hy.2.2
  have hj:=Nat.mul_le_mul_left (q*g.j) hy.2.1
  have hv:=Nat.mul_le_mul_left v.j hx.2.1
  simp only [_root_.max_zero] at ht
  simp only [dot,net88,mul_add,←mul_assoc]
  omega

def prefer88 (q:ℕ) (g:Tag) (v x y:Shape):ℕ:=
  let est:=net88 q 0 g.vector v x y
  if x.t=0 ∧ y.t≠0 then est else min est (q*Pass86.direct y (decide (x.t=0)))


theorem chNet (q:ℕ) (g v:Shape) {x z y:Shape} (hx:InBox x z) (hy:InBox z y) :
    q*dot g (ch z)+dot v x ≤ net88 q y.j g v x y+dot v z:=by
  refine le_trans ?_ (netAux q y.j g v hx hy)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left q
    (dot_mono86 (v:=g) (w:=g) (s:=ch z) (t:=⟨max z.b y.j,z.j,z.t⟩) ⟨le_rfl,le_rfl,le_rfl⟩ ⟨max_le_max le_rfl hy.2.1,le_rfl,le_rfl⟩)) _

theorem preferAux (q:ℕ) (g:Tag) (v:Shape) {x z y:Shape} (hx:InBox x z) (hy:InBox z y) :
    q*agree88 g y x.t z + dot v x ≤ prefer88 q g v x y + dot v z:=by
  have raw:=netAux q 0 g.vector v hx hy
  simp only [_root_.max_zero] at raw
  unfold agree88 prefer88
  dsimp only
  split
  · exact raw
  have hi:=dot_mono86 (v:=v) (w:=v) ⟨le_rfl,le_rfl,le_rfl⟩ hx
  rw [←min_add_add_right]
  exact le_min (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (min_le_left _ _)) _) raw)
    (Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_right _ _)) hi)

def adjusted88 (u v:ℕ) (g:Tag) (x y:Shape) (mix:Bool):Bill88:=
  let p:=program88 u v g x y y mix
  if mix then
    ⟨p.a,p.b,net88 (12*v) 0 g.vector p.a x y,net88 (12*v) y.j g.vector p.b x y⟩
  else
    ⟨p.a,p.b,prefer88 (12*v) g p.a x y,prefer88 (12*v) g p.b x y⟩

theorem moveExceed {r unit fee fee' k d:ℕ} {v x z w:Shape}
    (reb:fee+dot v x ≤ fee'+dot v z)
    (h:Exceed (multV88 r v) z w k d unit (r*fee)):
    Exceed (multV88 r v) x w k d unit (r*fee'):=by
  unfold Exceed at *
  rw [multV_dot] at h ⊢
  have := Nat.mul_le_mul_left d (Nat.mul_le_mul_left r reb)
  simp only [mul_add] at this
  omega


def ExceedsAny (r q k d:ℕ) (x w:Shape) (t:Bill88):Prop:=
  let z:=receipt88 r q t
  Exceed z.a x w k d z.unit z.fee ∨ Exceed z.b x w k d z.unit z.feeB

theorem reprice {u v r k d:ℕ} (g:Tag) (mix:Bool) {x z y w:Shape} (hx:InBox x z) (hy:InBox z y)
    (h:ExceedsAny r (pull88 u v) k d z w (program88 u v g x y z mix)) :
    ExceedsAny r (pull88 u v) k d x w (adjusted88 u v g x y mix):=by
  cases mix
  · rcases h with a|b
    · exact Or.inl (moveExceed (preferAux (12*v) g _ hx hy) a)
    exact Or.inr (moveExceed (preferAux (12*v) g _ hx hy) b)
  rcases h with a|b
  · have step:=netAux (12*v) 0 g.vector (mixBill u v g y).a hx hy
    simp only [_root_.max_zero] at step
    exact Or.inl (moveExceed step a)
  exact Or.inr (moveExceed (chNet (12*v) g.vector _ hx hy) b)


end Retained
end
end Koala6979.Proof07

