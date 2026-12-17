import ProximityPrize.SubmissionLower.Jet91PolarBase
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2300000
namespace Jet91
noncomputable section
namespace Polar
open Finset
open K1_13 (Shape)
open K1_13_6_2_4_1 (Grade positiveDiagonal positiveDiagonal_apply)
open Contact83Low48BentLattice (Cap)
open Contact83Low48Price (addBent bentIntegral)
open Koala6978.Jet4.Subcase2bCore (ambientMixZ)

abbrev Three := ℚ × ℚ × ℚ
abbrev Box := Three × ℚ
def delta {V : Type} [AddCommMonoid V] (x : V) (f : V → ℚ) (w : V) := f (w+x) - f w
def cube {V : Type} [AddCommMonoid V] (c : Fin 5 → V) (f : V → ℚ) (w : V)
    (s:Finset (Fin 5)) : ℚ := ∑ J ∈ s.powerset, (-1:ℚ)^(s.card-J.card) * f (w + ∑i∈J,c i)

theorem cube_insert {V : Type} [AddCommMonoid V] (c : Fin 5 → V) (f : V → ℚ) (w : V)
    (s:Finset (Fin 5)) (j:Fin 5) (hj : j ∉ s) :
    cube c f w (insert j s) = cube c (delta (c j) f) w s := by
  unfold cube
  rw [sum_powerset_insert hj,← sum_add_distrib]
  refine sum_congr rfl fun J hJ => ?_
  have h := mem_powerset.mp hJ
  have hc := card_le_card h
  have hn : j ∉ J := fun m => hj (h m)
  rw [card_insert_of_notMem hj,card_insert_of_notMem hn,show s.card+1-J.card=(s.card-J.card)+1 by omega,
    show s.card+1-(J.card+1)=s.card-J.card by omega,pow_succ,sum_insert hn,
    add_comm (c j),← add_assoc,delta]
  ring

theorem cube_body {V : Type} [AddCommMonoid V] (c : Fin 5 → V) (f : V → ℚ) (w : V) :
    cube c f w univ =
    delta (c 4) (delta (c 3) (delta (c 2) (delta (c 1) (delta (c 0) f)))) w := by
  rw [show (univ:Finset (Fin 5))=insert 0 (insert 1 (insert 2 (insert 3 (insert 4 ∅)))) by decide,
      cube_insert _ _ _ _ _ (by decide),cube_insert _ _ _ _ _ (by decide),
      cube_insert _ _ _ _ _ (by decide),cube_insert _ _ _ _ _ (by decide),
      cube_insert _ _ _ _ _ (by decide)]
  simp [cube]

theorem cube_loss {V : Type} [AddCommMonoid V] (c : Fin 5 → V) (f : V → ℚ) (w : V) :
    cube c f w univ =
    delta (c 4) (delta (c 1) (delta (c 0) (delta (c 3) (delta (c 2) f)))) w := by
  rw [show (univ:Finset (Fin 5))=insert 2 (insert 3 (insert 0 (insert 1 (insert 4 ∅)))) by decide,
      cube_insert _ _ _ _ _ (by decide),cube_insert _ _ _ _ _ (by decide),
      cube_insert _ _ _ _ _ (by decide),cube_insert _ _ _ _ _ (by decide),
      cube_insert _ _ _ _ _ (by decide)]
  simp [cube]

def integral (a : Cap) : ℤ := bentIntegral a.1.b a.1.j a.1.t a.2
private def slots : List (Fin 5) := [0, 1, 2, 3, 4]
private theorem sublists_slots :
    (↑(slots.sublists.map List.toFinset) : Multiset (Finset (Fin 5))) =
      (Finset.univ : Finset (Fin 5)).powerset.val := by
  decide
private theorem fold_cap (B : Fin 5 → Cap) (l : List (Fin 5)) (hl : l.Nodup) (acc : Cap) :
    (l.map B).foldl addBent acc = Contact83Low48BentLattice.Add acc (Contact83Low48BentLattice.Sum l.toFinset B) := by
  induction l generalizing acc with
  | nil =>
    rcases acc with ⟨⟨b,j,t⟩, h⟩
    simp [Contact83Low48BentLattice.Add, Contact83Low48BentLattice.Sum, Shape.plus]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    rw [List.map_cons, List.foldl_cons, ih hl, List.toFinset_cons]
    simp [Contact83Low48BentLattice.Add, addBent, Contact83Low48BentLattice.Sum, Shape.plus,
      Finset.sum_insert (mt List.mem_toFinset.mp hi), Nat.add_assoc]
private theorem fold_charge {α : Type*} (f : α → ℤ) (l : List α) (a : ℤ) :
    l.foldl (fun s x => s + f x) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih => simp [ih, add_assoc]
def vec (x:Shape) : Three := (x.b,x.j,x.t)
def put (x:Cap) : Box := (vec x.1,x.2)
def orig (x:Box) := Contact83Low48BentVolume.bentIntegral x.1.1 x.1.2.1 x.1.2.2 x.2

private theorem slot_mix (B : Fin 5 → Cap) :
    ambientMixZ (B 0) (B 1) (B 2) (B 3) (B 4) =
    ∑ J ∈ (univ : Finset (Fin 5)).powerset, (-1 : ℤ) ^ (5 - J.card) *
        integral (Contact83Low48BentLattice.Sum J B) := by
  classical
  change (slots.map B).sublists.foldl (fun acc boxes =>
    let s := boxes.foldl addBent (⟨0, 0, 0⟩, 0)
    acc + (-1 : ℤ) ^ (5 - boxes.length) *
      Contact83Low48Price.bentIntegral s.1.b s.1.j s.1.t s.2) 0 = _
  let charge := fun J : Finset (Fin 5) => (-1 : ℤ) ^ (5 - J.card) * integral (Contact83Low48BentLattice.Sum J B)
  rw [List.sublists_map, fold_charge, zero_add, List.map_map]
  calc
    _ = (slots.sublists.map (charge ∘ List.toFinset)).sum := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro l hl
      have hn := (List.mem_sublists.mp hl).nodup (show slots.Nodup by decide)
      simp only [Function.comp_apply, List.length_map, fold_cap B l hn]
      simp [charge, List.toFinset_card_of_nodup hn, integral, Contact83Low48BentLattice.Add, Shape.plus]
    _ = ∑ J ∈ (Finset.univ : Finset (Fin 5)).powerset, charge J := by
      rw [← List.map_map]
      change (Multiset.map charge (↑(slots.sublists.map List.toFinset) :
        Multiset (Finset (Fin 5)))).sum = _
      rw [sublists_slots]
      rfl

theorem mix_body (B:Fin 5 → Cap) :
    (ambientMixZ (B 0) (B 1) (B 2) (B 3) (B 4):ℚ) =
    cube (fun i=>put (B i)) orig 0 univ := by
  rw [slot_mix]
  simp only [cube,Finset.card_univ,Fintype.card_fin,zero_add,Int.cast_sum,
    Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,integral,
    Contact83Low48BentVolume.cast_price_integral]
  refine sum_congr rfl fun J hJ => ?_
  simp only [put,orig,vec,Contact83Low48BentLattice.Sum,Prod.fst_sum,Prod.snd_sum,Nat.cast_sum]

theorem mix_orig (c:Fin 5 → Wide) :
    (ambientMixZ (cap (c 0)) (cap (c 1)) (cap (c 2)) (cap (c 3)) (cap (c 4)):ℚ) =
    ∑ J ∈ (univ:Finset (Fin 5)).powerset, (-1:ℚ)^(5-J.card) *
      orig (put (cap (sum91 c (positiveDiagonal J)))) := by
  rw [slot_mix (fun i => cap (c i))]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,integral]
  rw [← Contact83Low48BentPolarization.remove_baseline (fun i => cap (c i))]
  refine sum_congr rfl fun J hJ => ?_
  dsimp only
  rw [Contact83Low48BentVolume.cast_price_integral]
  simp only [put,orig,vec,cap,sum91,Contact83Low48BentLattice.Sum,
    Contact83Low48BentLattice.Scale,K1_13.Shape.scale,Wide.H,Nat.mul_add,Finset.sum_add_distrib]

def tri (x d:Three) := terms x.1 x.2.1 x.2.2 d.1 d.2.1 d.2.2
def ray : Three := (1/2,2,1)
def mc (a x:Three) := 120 * (tri x a).c31
def flat (v:ℚ) (d x:Three) :=
  60 * ((tri x d).c22 * (2*v)^3 * (1/3) +
    (tri x d).c13 * (2*v)^4 * (1/4) + (tri x d).c04 * (2*v)^5 * (1/5))

def wedge (a:Three) (w:Box) :=
  w.2^2 * mc a w.1 + flat w.2 (ray+a) w.1 - flat w.2 ray w.1

def tilt (W:Wide) : Box :=
  (((W.L.b:ℚ)-W.u,(W.L.j:ℚ)-4*W.u,(W.L.t:ℚ)-2*W.u),W.v)

theorem split_core (b j t u v:ℚ) :
    60 * ((terms b j t (1/2) 2 1).step5 (2*u) +
      (terms (b-u) (j-4*u) (t-2*u) (1/2) 2 1).step5 (2*v)) =
    Contact83Low48BentVolume.bentIntegral b j t (u+v) := by
  simp only [terms,Quartic.step5,Contact83Low48BentVolume.bentIntegral,
    Contact83Low48BentVolume.coeff5]
  ring
theorem split_flat (x a:Three) (v:ℚ) :
    60 * ((tri x (ray+a)).step5 (2*v) - (tri x ray).step5 (2*v)) =
    wedge a (x,v) := by
  simp only [wedge,mc,flat,tri,ray,Prod.fst_add,Prod.snd_add,terms,Quartic.step5]
  ring

theorem separate (A:Shape) (W:Wide) :
    geom91 A W = orig (put (cap W)) + wedge (vec A) (tilt W) := by
  rcases W with ⟨⟨b,j,t⟩,u,v⟩
  let x : Three := ((b:ℚ)-u, (j:ℚ)-4*u, (t:ℚ)-2*u)
  have he := split_flat x (vec A) v
  have hc := split_core b j t u v
  simp only [x,tri,ray,vec,Prod.fst_add,Prod.snd_add] at he
  simp only [geom91,coeff5,orig,put,cap,vec,Wide.H,Nat.cast_add,tilt]
  linear_combination hc + he

def triDiff (p q g:Three) (f:Three → ℚ) (x:Three) :=
  delta g (delta q (delta p f)) x
def low (f:Three → ℚ) : Prop := ∀ p q g x : Three, triDiff p q g f x = 0

def quad (c0 cb cj ct cbj cbt cjj cjt ctt:ℚ) (x:Three) : ℚ :=
  c0 + cb*x.1 + cj*x.2.1 + ct*x.2.2 + cbj*x.1*x.2.1 + cbt*x.1*x.2.2 +
  cjj*x.2.1^2 + cjt*x.2.1*x.2.2 + ctt*x.2.2^2

theorem low_quad (c0 cb cj ct cbj cbt cjj cjt ctt:ℚ) :
    low (quad c0 cb cj ct cbj cbt cjj cjt ctt) := by
  intro p q g x
  simp only [triDiff,delta,quad,Prod.fst_add,Prod.snd_add]
  ring

def vert (a x:Three) : ℚ := orig (x+a,1)-orig (x,1)

theorem low_flat (a:Three) (v:ℚ) : low (flat v a) := by
  have he : (flat v a) = quad
      (1536*v^5*a.1*a.2.1^2*a.2.2 - 4608*v^5*a.1*a.2.1*a.2.2^2 + 4608*v^5*a.1*a.2.2^3 - 768*v^5*a.2.1^3*a.2.2 + 2688*v^5*a.2.1^2*a.2.2^2 - 3840*v^5*a.2.1*a.2.2^3 + 1728*v^5*a.2.2^4)
      (- 960*v^4*a.2.1^2*a.2.2 + 2880*v^4*a.2.1*a.2.2^2 - 2880*v^4*a.2.2^3)
      (- 1920*v^4*a.1*a.2.1*a.2.2 + 2880*v^4*a.1*a.2.2^2 + 1440*v^4*a.2.1^2*a.2.2 - 3360*v^4*a.2.1*a.2.2^2 + 2400*v^4*a.2.2^3)
      (- 960*v^4*a.1*a.2.1^2 + 5760*v^4*a.1*a.2.1*a.2.2 - 8640*v^4*a.1*a.2.2^2 + 480*v^4*a.2.1^3 - 3360*v^4*a.2.1^2*a.2.2 + 7200*v^4*a.2.1*a.2.2^2 - 4320*v^4*a.2.2^3)
      (1280*v^3*a.2.1*a.2.2 - 1920*v^3*a.2.2^2)
      (640*v^3*a.2.1^2 - 3840*v^3*a.2.1*a.2.2 + 5760*v^3*a.2.2^2)
      (640*v^3*a.1*a.2.2 - 960*v^3*a.2.1*a.2.2 + 1120*v^3*a.2.2^2)
      (1280*v^3*a.1*a.2.1 - 3840*v^3*a.1*a.2.2 - 960*v^3*a.2.1^2 + 4480*v^3*a.2.1*a.2.2 - 4800*v^3*a.2.2^2)
      (- 1920*v^3*a.1*a.2.1 + 5760*v^3*a.1*a.2.2 + 1120*v^3*a.2.1^2 - 4800*v^3*a.2.1*a.2.2 + 4320*v^3*a.2.2^2) := by
    funext w
    simp only [quad,flat,tri,terms]
    ring
  rw [he]
  apply low_quad
theorem low_move (a p:Three) : low (fun w => mc a (w+p)-mc a w) := by
  have he : (fun w => mc a (w+p)-mc a w) = quad
      (- 480*p.1*p.2.1^2*a.2.2 - 960*p.1*p.2.1*p.2.2*a.2.1 + 2880*p.1*p.2.1*p.2.2*a.2.2 + 1440*p.1*p.2.2^2*a.2.1 - 4320*p.1*p.2.2^2*a.2.2 + 240*p.2.1^3*a.2.2 - 480*p.2.1^2*p.2.2*a.1 + 720*p.2.1^2*p.2.2*a.2.1 - 1680*p.2.1^2*p.2.2*a.2.2 + 1440*p.2.1*p.2.2^2*a.1 - 1680*p.2.1*p.2.2^2*a.2.1 + 3600*p.2.1*p.2.2^2*a.2.2 - 1440*p.2.2^3*a.1 + 1200*p.2.2^3*a.2.1 - 2160*p.2.2^3*a.2.2)
      (- 480*p.2.1^2*a.2.2 - 960*p.2.1*p.2.2*a.2.1 + 2880*p.2.1*p.2.2*a.2.2 + 1440*p.2.2^2*a.2.1 - 4320*p.2.2^2*a.2.2)
      (- 960*p.1*p.2.1*a.2.2 - 960*p.1*p.2.2*a.2.1 + 2880*p.1*p.2.2*a.2.2 + 720*p.2.1^2*a.2.2 - 960*p.2.1*p.2.2*a.1 + 1440*p.2.1*p.2.2*a.2.1 - 3360*p.2.1*p.2.2*a.2.2 + 1440*p.2.2^2*a.1 - 1680*p.2.2^2*a.2.1 + 3600*p.2.2^2*a.2.2)
      (- 960*p.1*p.2.1*a.2.1 + 2880*p.1*p.2.1*a.2.2 + 2880*p.1*p.2.2*a.2.1 - 8640*p.1*p.2.2*a.2.2 - 480*p.2.1^2*a.1 + 720*p.2.1^2*a.2.1 - 1680*p.2.1^2*a.2.2 + 2880*p.2.1*p.2.2*a.1 - 3360*p.2.1*p.2.2*a.2.1 + 7200*p.2.1*p.2.2*a.2.2 - 4320*p.2.2^2*a.1 + 3600*p.2.2^2*a.2.1 - 6480*p.2.2^2*a.2.2)
      (- 960*p.2.1*a.2.2 - 960*p.2.2*a.2.1 + 2880*p.2.2*a.2.2)
      (- 960*p.2.1*a.2.1 + 2880*p.2.1*a.2.2 + 2880*p.2.2*a.2.1 - 8640*p.2.2*a.2.2)
      (- 480*p.1*a.2.2 + 720*p.2.1*a.2.2 - 480*p.2.2*a.1 + 720*p.2.2*a.2.1 - 1680*p.2.2*a.2.2)
      (- 960*p.1*a.2.1 + 2880*p.1*a.2.2 - 960*p.2.1*a.1 + 1440*p.2.1*a.2.1 - 3360*p.2.1*a.2.2 + 2880*p.2.2*a.1 - 3360*p.2.2*a.2.1 + 7200*p.2.2*a.2.2)
      (1440*p.1*a.2.1 - 4320*p.1*a.2.2 + 1440*p.2.1*a.1 - 1680*p.2.1*a.2.1 + 3600*p.2.1*a.2.2 - 4320*p.2.2*a.1 + 3600*p.2.2*a.2.1 - 6480*p.2.2*a.2.2) := by
    funext w
    simp only [quad,mc,tri,terms,Prod.fst_add,Prod.snd_add]
    ring
  rw [he]
  apply low_quad
theorem low_vert (a:Three) : low (fun w => vert a w+mc a w) := by
  have he : (fun w => vert a w+mc a w) = quad
      (- 960*a.1 + 640*a.1*a.2.1 - 480*a.1*a.2.1^2 + 480*a.1*a.2.1^2*a.2.2 + 960*a.1*a.2.1*a.2.2 - 1440*a.1*a.2.1*a.2.2^2 + 640*a.1*a.2.2 - 1440*a.1*a.2.2^2 + 1440*a.1*a.2.2^3 + 960*a.2.1 - 480*a.2.1^2 + 240*a.2.1^3 - 240*a.2.1^3*a.2.2 - 480*a.2.1^2*a.2.2 + 840*a.2.1^2*a.2.2^2 - 320*a.2.1*a.2.2 + 960*a.2.1*a.2.2^2 - 1200*a.2.1*a.2.2^3 + 160*a.2.2^2 - 480*a.2.2^3 + 540*a.2.2^4)
      (640*a.2.1 - 480*a.2.1^2 + 480*a.2.1^2*a.2.2 + 960*a.2.1*a.2.2 - 1440*a.2.1*a.2.2^2 + 640*a.2.2 - 1440*a.2.2^2 + 1440*a.2.2^3)
      (640*a.1 - 960*a.1*a.2.1 + 960*a.1*a.2.1*a.2.2 + 960*a.1*a.2.2 - 1440*a.1*a.2.2^2 - 960*a.2.1 + 720*a.2.1^2 - 720*a.2.1^2*a.2.2 - 960*a.2.1*a.2.2 + 1680*a.2.1*a.2.2^2 - 320*a.2.2 + 960*a.2.2^2 - 1200*a.2.2^3)
      (640*a.1 + 960*a.1*a.2.1 + 480*a.1*a.2.1^2 - 2880*a.1*a.2.1*a.2.2 - 2880*a.1*a.2.2 + 4320*a.1*a.2.2^2 - 320*a.2.1 - 480*a.2.1^2 - 240*a.2.1^3 + 1680*a.2.1^2*a.2.2 + 1920*a.2.1*a.2.2 - 3600*a.2.1*a.2.2^2 + 320*a.2.2 - 1440*a.2.2^2 + 2160*a.2.2^3)
      (- 960*a.2.1 + 960*a.2.1*a.2.2 + 960*a.2.2 - 1440*a.2.2^2)
      (960*a.2.1 + 480*a.2.1^2 - 2880*a.2.1*a.2.2 - 2880*a.2.2 + 4320*a.2.2^2)
      (- 480*a.1 + 480*a.1*a.2.2 + 720*a.2.1 - 720*a.2.1*a.2.2 - 480*a.2.2 + 840*a.2.2^2)
      (960*a.1 + 960*a.1*a.2.1 - 2880*a.1*a.2.2 - 960*a.2.1 - 720*a.2.1^2 + 3360*a.2.1*a.2.2 + 1920*a.2.2 - 3600*a.2.2^2)
      (- 1440*a.1 - 1440*a.1*a.2.1 + 4320*a.1*a.2.2 + 960*a.2.1 + 840*a.2.1^2 - 3600*a.2.1*a.2.2 - 1440*a.2.2 + 3240*a.2.2^2) := by
    funext w
    simp only [quad,vert,orig,mc,tri,terms,Contact83Low48BentVolume.bentIntegral,Contact83Low48BentVolume.coeff5,Prod.fst_add,Prod.snd_add]
    ring
  rw [he]
  apply low_quad

theorem static (a p q g x:Three) :
    triDiff p q g (mc a) x = triDiff p q g (mc a) 0 := by
  have he := low_move a x p q g 0
  simp only [triDiff,delta,add_zero,add_comm,add_left_comm] at he ⊢
  linear_combination he

theorem vert_three (a p q g x:Three) :
    triDiff p q g (vert a) x = - triDiff p q g (mc a) 0 := by
  rw [← static a p q g x]
  have he := low_vert a p q g x
  simp only [triDiff,delta] at he ⊢
  linear_combination he

theorem wedge_three (a p q g x:Three) (v:ℚ) :
    triDiff p q g (fun y=>wedge a (y,v)) x = v^2 * triDiff p q g (mc a) 0 := by
  rw [← static a p q g x]
  have he := low_flat (ray+a) v p q g x
  have he' := low_flat ray v p q g x
  simp only [triDiff,delta,wedge] at he he' ⊢
  linear_combination he - he'

theorem spatial (p q g x:Three) (v:ℚ) (f:Box→ℚ) :
    delta (g,0) (delta (q,0) (delta (p,0) f)) (x,v) =
    triDiff p q g (fun y=>f (y,v)) x := by
  simp [triDiff,delta,Prod.mk_add_mk]

theorem wedge_charge (a p q g:Three) (D:Fin 5→Box) (w:Box)
    (hp:D 0=(p,0)) (hq:D 1=(q,0)) (hg:D 2=(g,0)) :
    cube D (wedge a) w univ = 2*(D 3).2*(D 4).2 * triDiff p q g (mc a) 0 := by
  rw [cube_body,hp,hq,hg]
  have hφ (z:Box) :
      delta (g,0) (delta (q,0) (delta (p,0) (wedge a))) z =
      z.2^2 * triDiff p q g (mc a) 0 := by
    rcases z with ⟨x,v⟩
    rw [spatial, wedge_three]
  let f := delta (g,0) (delta (q,0) (delta (p,0) (wedge a)))
  change (f (w+D 4+D 3)-f (w+D 4))-(f (w+D 3)-f w)=_
  unfold f
  rw [hφ,hφ,hφ,hφ]
  simp only [Prod.snd_add]
  ring

theorem orig_charge (a p q g:Three) (D:Fin 5→Box)
    (hp:D 0=(p,0)) (hq:D 1=(q,0)) (hv:D 2=(0,1))
    (ha:D 3=(a,0)) (hg:D 4=(g,0)) :
    cube D orig 0 univ = - triDiff p q g (mc a) 0 := by
  have he (x:Three) : orig (x,0) = 0 := by
    simp [orig,Contact83Low48BentVolume.bentIntegral,Contact83Low48BentVolume.coeff5]
  have hv' : (fun y=>delta (a,0) (delta ((0:Three),1) orig) (y,0)) = vert a := by
    funext y
    simp [vert,delta,Prod.mk_add_mk,he]
  rw [cube_loss,hp,hq,hv,ha,hg]
  rw [show (0:Box)=(0,0) from rfl,spatial,hv',vert_three]

private theorem rowCount (J:Finset (Fin 5)) (f:Fin 5→ℕ) :
    (∑i,positiveDiagonal J i*f i)=(∑i,f i) + ∑i∈J,f i := by
  have he (i:Fin 5): positiveDiagonal J i*f i=f i+(if i∈J then f i else 0) := by
    rw [positiveDiagonal_apply]
    split <;> omega
  simp only [he,sum_add_distrib,sum_ite_mem,univ_inter]

theorem tilt_sum (c:Fin 5→Wide) (J:Finset (Fin 5)) :
    tilt (sum91 c (positiveDiagonal J)) =
    (∑i,tilt (c i)) + ∑i∈J,tilt (c i) := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  all_goals
    simp only [tilt,sum91,Prod.fst_sum,Prod.snd_sum,Prod.fst_add,Prod.snd_add,
      rowCount,Nat.cast_add,Nat.cast_sum,Finset.sum_sub_distrib,← Finset.mul_sum]
  all_goals ring

theorem body_eq (A:Shape) (c:Fin 5→Wide) :
    (∑ J∈(univ:Finset (Fin 5)).powerset,(-1:ℚ)^(5-J.card) *
        geom91 A (sum91 c (positiveDiagonal J))) =
    (ambientMixZ (cap (c 0)) (cap (c 1)) (cap (c 2)) (cap (c 3)) (cap (c 4)):ℚ) +
      cube (fun i=>tilt (c i)) (wedge (vec A)) (∑i,tilt (c i)) univ := by
  rw [mix_orig]
  simp only [cube,separate,tilt_sum,Finset.card_univ,Fintype.card_fin,mul_add,sum_add_distrib]

def bars (A:Shape) (c:Fin 5→Wide) : Fin 5→Cap :=
  ![cap (c 0),cap (c 1),(⟨0,0,0⟩,1),(A,0),(graphDown (c 2),0)]

theorem loss_eq (A:Shape) (c:Fin 5→Wide) (h0:(c 0).H=0) (h1:(c 1).H=0) :
    (ambientMixZ (cap (c 0)) (cap (c 1)) (⟨0,0,0⟩,1) (A,0) (graphDown (c 2),0):ℚ) =
    -triDiff (vec (c 0).L) (vec (c 1).L) (vec (graphDown (c 2))) (mc (vec A)) 0 := by
  change (ambientMixZ (bars A c 0) (bars A c 1) (bars A c 2) (bars A c 3) (bars A c 4):ℚ) = _
  rw [mix_body (bars A c)]
  apply orig_charge
  · change (vec (c 0).L, ((c 0).H:ℚ)) = _
    rw [h0,Nat.cast_zero]
  · change (vec (c 1).L, ((c 1).H:ℚ)) = _
    rw [h1,Nat.cast_zero]
  · change (((↑(0:ℕ):ℚ),(↑(0:ℕ):ℚ),(↑(0:ℕ):ℚ)),(↑(1:ℕ):ℚ)) = _
    simp only [Nat.cast_zero,Nat.cast_one]
    rfl
  · change (vec A,(↑(0:ℕ):ℚ)) = _
    rw [Nat.cast_zero]
  · change (vec (graphDown (c 2)),(↑(0:ℕ):ℚ)) = _
    rw [Nat.cast_zero]

theorem tilt_zero (W:Wide) (h:W.H=0) : tilt W = (vec W.L,0) := by
  have hu : W.u=0 := by unfold Wide.H at h;omega
  have hv : W.v=0 := by unfold Wide.H at h;omega
  simp [tilt,vec,hu,hv]

theorem tilt_graph (W:Wide) (hu:W.u=1) (hv:W.v=0)
    (hb:1≤W.L.b) (hj:4≤W.L.j) (ht:2≤W.L.t) :
    tilt W = (vec (graphDown W),0) := by
  simp only [tilt,vec,graphDown,hu,hv,Nat.cast_sub hb,Nat.cast_sub hj,Nat.cast_sub ht]
  norm_num
end Polar

open Finset
open K1_13 (Shape)
open K1_13_6_2_4_1 (positiveDiagonal)
open Polar





theorem mixed91 (A:Shape) (c:Fin 5→Wide)
    (h0:(c 0).H=0) (h1:(c 1).H=0) (h2:(c 2).u=1) (h3:(c 2).v=0)
    (hb:1≤(c 2).L.b) (hj:4≤(c 2).L.j) (ht:2≤(c 2).L.t) :
    (∑ J∈(univ:Finset (Fin 5)).powerset,(-1:ℚ)^(5-J.card) *
        geom91 A (sum91 c (positiveDiagonal J))) = (priceZ A c : ℚ) := by
  rw [body_eq, wedge_charge (vec A) (vec (c 0).L) (vec (c 1).L) (vec (graphDown (c 2)))
    (fun i => tilt (c i)) (∑i,tilt (c i)) (tilt_zero _ h0) (tilt_zero _ h1)
    (tilt_graph _ h2 h3 hb hj ht)]
  simp only [priceZ,Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,loss_eq A c h0 h1,
    tilt]
  ring

end
end Jet91

