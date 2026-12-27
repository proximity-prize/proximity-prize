import ProximityPrize.SubmissionLower.LegacyPart214
set_option linter.all false
set_option Elab.async false

set_option linter.unusedSectionVars false

/- Adapted from the slope argument in Estuary001, 026, 027 and 029 at 39db4b51. -/
/- ChallisGrid7101 -/
section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail.ChallisGrid7101
open Finset Koala73.Trim
end Koala73.Slices.Orbit.Sail.ChallisGrid7101
end
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail.ChallisGrid7101
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {r : I → K} {g : Decoders} {t u : Finset K} {d : ℕ} {S : Finset I}
def Present (r : I → K) (g : Decoders) (t : Finset K) (S : Finset I) : Prop :=
  ∀ z ∈ t, 178363 ≤ (S ∩ marks r (g z)).card
section
open Sail
attribute [local irreducible] Trim.width Trim.count Trim.supply
end
section
open Screen (OnCurve sees readErrors baseF shift_inj shift_ne)
open Koala73.Window (errors spanCost span_le)
variable {J : Type} {x : K → J → Generic} {B : Screen.Forms J} {G : ℕ → Screen.Forms J}
def level (d : ℕ) := (178363-d)*(178363-d)
def price (e m n : ℕ) := 178363*(e*m + spanCost e*n)
def priced (d e m n : ℕ) := price e m n + level d*(m+n)
theorem error_eq (h : OnCurve x g u B G d) {z : K} (hz : z ∈ sees x B u)
    (hd : (g z).natDegree ≤ d) :
    errors S (readErrors d r B G) (x z) = S \ marks r (g z) := by
  obtain ⟨hu,hb⟩ := mem_filter.mp hz
  ext i
  simp only [errors,mem_sdiff,marks,mem_filter,mem_univ,true_and,
    Screen.value h hu hd,mul_ne_zero_iff,pow_ne_zero _ hb,ne_eq,(map_eq_zero_iff _ baseF.injective),
    sub_eq_zero,not_false_eq_true]
theorem separate (hg : Packet r g t d) {y z : K} (hz : z ∈ t) (hy : y ∈ t)
    (hne : g z ≠ g y) {H : Finset I} (hs : H ⊆ S ∩ marks r (g y)) (hc : H.card = 178363) :
    178363-d ≤ (H ∩ (S \ marks r (g z))).card := by
  have hp : (H ∩ marks r (g z)).card ≤ (g z - g y).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero (sub_ne_zero.mpr hne)
      P1.node.injective.injOn
    intro i hi
    rw [Polynomial.eval_sub,(mem_filter.mp (mem_inter.mp hi).2).2,
      (mem_filter.mp (mem_inter.mp (hs (mem_inter.mp hi).1)).2).2,sub_self]
  have hh := hp.trans ((Polynomial.natDegree_sub_le ..).trans (max_le (hg.degree _ hz) (hg.degree _ hy)))
  have he : H ∩ (S \ marks r (g z)) = H \ marks r (g z) := by
    ext i
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,(mem_inter.mp (hs h.1)).1,h.2⟩⟩
  rw [he]
  have := card_sdiff_add_card_inter H (marks r (g z))
  omega
theorem active (hg : Packet r g t d) (hp : Present r g t S) (hd : d ≤ 136304) (hs : u ⊆ t)
    (h : OnCurve x g u B G d) (hn : (sees x B u).Nonempty) :
    ∃ e, e+178363 ≤ S.card ∧ ∃ z ∈ sees x B u, ∃ q : Screen.Forms J, eval (x z) q ≠ 0 ∧
      (∀ (w : J → ℕ) m n, WeightCap w n B → (∀ l ≤ d, WeightCap w (m+l*n) (G l)) →
        WeightCap w (price e m n) q) ∧
      ∀ y ∈ sees x B u, g y ≠ g z → q ∈ thick (x y) (level d) := by
  obtain ⟨z,hz,hm⟩ := exists_max_image (sees x B u) (fun y => (S \ marks r (g y)).card) hn
  have ht : ∀ y ∈ sees x B u, y ∈ t := fun _ hy => hs (mem_filter.mp hy).1
  have hh : ∀ y ∈ sees x B u, errors S (readErrors d r B G) (x y) = S \ marks r (g y) :=
    fun y hy => error_eq h hy (hg.degree y (ht y hy))
  have hmass := hp _ (ht _ hz)
  obtain ⟨H,hH,hc⟩ := exists_subset_card_eq hmass
  have he : (S \ marks r (g z)).card + 178363 ≤ S.card := by
    have := card_sdiff_add_card_inter S (marks r (g z))
    omega
  have hcount : (S \ marks r (g z)).card + d + (178363-d) ≤ S.card := by omega
  have hsep : Disjoint H (errors S (readErrors d r B G) (x z)) := by
    rw [hh _ hz]
    exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (mem_inter.mp (hH hi)).2
  obtain ⟨q,hq,hq',hq''⟩ := Window.cycle (c:=baseF ∘ r) (G:=G) (B:=B)
    shift_inj (fun i _ => shift_ne i)
    (congrArg Finset.card (hh z hz) : (errors S (readErrors d r B G) (x z)).card =
      (S \ marks r (g z)).card)
    (mem_filter.mp hz).2 (by decide : 0 < 178363) (Nat.sub_le 178363 d) hcount hc
    (hH.trans inter_subset_left) hsep
  refine ⟨_,he,z,hz,q,hq,hq',?_⟩
  intro y hy hne
  unfold readErrors at hh
  refine hq'' (x y) (mem_filter.mp hy).2 ?_ ?_
  · rw [hh y hy]
    exact hm y hy
  rw [hh y hy]
  exact separate hg (ht y hy) (ht z hz) hne hH hc
theorem capture (hg : Packet r g t d) (hpres : Present r g t S) (hd : d ≤ 136304) (hs : u ⊆ t)
    (h : OnCurve x g u B G d) (hn : (sees x B u).Nonempty)
    (hv : ∀ z, ∃ y ∈ sees x B u, g y ≠ g z)
    (j : J) (hx : ∀ z, x z j = toGeneric (g z))
    (P : Ideal (Screen.Forms J)) (hp : P.IsPrime)
    (hon : ∀ {q}, q ∈ P → ∀ {z}, z ∈ u → eval (x z) q = 0) :
    ∃ e, e+178363 ≤ S.card ∧ ∃ q : Screen.Forms J, q ∉ P ∧ (∀ z ∈ u, q ∈ thick (x z) (level d)) ∧
      ∀ (w : J → ℕ) m n, w j ≤ m → WeightCap w n B →
      (∀ l ≤ d, WeightCap w (m+l*n) (G l)) → WeightCap w (priced d e m n) q := by
  obtain ⟨e,he,z,hz,q,hq,hw,hm⟩ := ChallisGrid7101.active hg hpres hd hs h hn
  let f := (MvPolynomial.X j - C (x z j)) * B
  refine ⟨e,he,q * f ^ (level d), ?_, ?_, ?_⟩
  · intro ht'
    have hf := hp.mem_of_pow_mem _ ((hp.mem_or_mem ht').resolve_left
      (fun hh => hq (hon hh (mem_filter.mp hz).1)))
    obtain ⟨y,hy,hy'⟩ := hv z
    have hyz := hon hf (mem_filter.mp hy).1
    unfold f at hyz
    rw [map_mul,map_sub,eval_X,eval_C,hx,hx] at hyz
    exact hy' (injGeneric (sub_eq_zero.mp ((mul_eq_zero.mp hyz).resolve_right (mem_filter.mp hy).2)))
  · intro y hy
    by_cases hf : eval (x y) f = 0
    · have hu : f ∈ thick (x y) 1 := by rw [thick_one,aeval_eq_eval,hf]
      exact Ideal.mul_mem_left _ _ (thick_pow (x y) _ (Ideal.pow_mem_pow hu _))
    have ht' : eval (x y) B ≠ 0 :=
      fun hb => hf (by unfold f;rw [map_mul,hb,mul_zero])
    have hne : g y ≠ g z :=
      fun hh => hf (by unfold f;rw [map_mul,map_sub,eval_X,eval_C,hx,hx,hh,sub_self,zero_mul])
    exact Ideal.mul_mem_right _ _ (hm y (mem_filter.mpr ⟨hy,ht'⟩) hne)
  intro w m n hj hb hG
  have hl : WeightCap w m (MvPolynomial.X j - C (x z j)) :=
    ((WeightCap.var (w:=w) _).mono hj).sub ((WeightCap.const _).mono (Nat.zero_le _))
  exact (hw w m n hb hG).mul ((hl.mul hb).pow _)
end
section
open Sail
variable {V : Cloud g t} {i : Sail.J} {p : Series}
end
end Koala73.Slices.Orbit.Sail.ChallisGrid7101
end
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin
variable {u : Words} {f g : Decoders} {s t : Finset K}
variable {w : K} {J : Finset I}
namespace Sail.ChallisGrid7101
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
end Sail.ChallisGrid7101
end Koala73.Slices.Orbit
end
end

/- HemlockGrid71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail.Hemlock7101
open Finset Koala73.Trim
theorem load_cost : width 77 242 (count 77 185) = 18068114 := by
  have hh := charged (W:=77) (B:=242) (m:=185)
  rw [show tally 77 (debit 77 242 185) = 36136228 by decide +kernel] at hh
  omega
theorem zero_degree : width 77 242 (supply (185*178363) 0) = 10526768305820 := by
  have hh := earned (E:=185*178363) (d:=0) (by decide : 77 ≤ 242) (by decide)
  rw [show tally 77 (credit 242 (185*178363) 0) = 21053536611640 by decide +kernel] at hh
  omega
theorem one_degree : width 77 242 (supply (185*178363) 1) = 10526723766000 := by
  have hh := earned (E:=185*178363) (d:=1) (by decide : 77 ≤ 242) (by decide)
  rw [show tally 77 (credit 242 (185*178363) 1) = 21053447532000 by decide +kernel] at hh
  omega
theorem slope_cost (d : ℕ) :
    10526768305820 ≤ width 77 242 (supply (185*178363) d) + d*44539820 := by
  have hstep (i b c : ℕ) (hi : i+b+c ≤ 185*178363) :
      supply (185*178363) 0 i b c + d*supply (185*178363) 1 i b c ≤
        supply (185*178363) d i b c + d*supply (185*178363) 0 i b c := by
    unfold supply
    rw [zero_mul,Nat.sub_zero,one_mul,Nat.mul_sub]
    have := Nat.mul_le_mul_left d (by omega : i+b+c ≤ 185*178363+(b+2*c))
    omega
  have hh : width 77 242 (supply (185*178363) 0) + d*width 77 242 (supply (185*178363) 1) ≤
      width 77 242 (supply (185*178363) d) + d*width 77 242 (supply (185*178363) 0) := by
    simp only [width,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro c hc
    apply sum_le_sum
    intro b hb
    apply sum_le_sum
    intro i hi
    have := mem_range.mp hc
    have := mem_range.mp hb
    have := mem_range.mp hi
    exact hstep i b c (by omega)
  rw [zero_degree,one_degree] at hh
  omega
theorem site_price {n d : ℕ} (hd : d ≤ 135438) (hs : n+d ≤ 382938) :
    n * width 77 242 (count 77 185) < width 77 242 (supply (185*178363) d) := by
  rw [load_cost]
  have := slope_cost d
  omega
end Koala73.Slices.Orbit.Sail.Hemlock7101
end
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 35000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Sail.Hemlock7101
open Geometry MvPolynomial Finset PolynomialDifferential ReedSolomon.HiddenDerivative
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Polynomial Classical
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {r : I → K} {g : Decoders} {t u : Finset K} {d : ℕ} {S : Finset I}
open ChallisGrid7101 (Present)
section
open Sail
attribute [local irreducible] Trim.width Trim.count Trim.supply
theorem shortened (h : Packet r g t d) (hm : Present r g t S)
    (hd : 127607 ≤ d) (hu : d ≤ 135438) (hs : S.card+d ≤ 382938) :
    ∃ (V : Cloud g t), ∃ i p, Regular V i p := by
  let x : ↥S → K := fun i => P1.node i.val
  let y : ↥S → K := fun i => r i.val
  have hx : Function.Injective x := fun i j h => Subtype.ext (P1.node.injective h)
  obtain ⟨p,hp,hc,hv⟩ := Trim.equation (m:=185) (n:=178363) (d:=d) (W:=77) (B:=242)
    x y hx (by omega) (by decide) (by decide)
    (by rw [Fintype.card_coe]; exact site_price hu hs)
  have hh := fee_simple hc
  have ht (z : K) (hz : z ∈ t) : eval (jet g z) p = 0 := by
    let H : Finset ↥S := univ.filter fun i => i.val ∈ marks r (g z)
    apply hv _ (h.degree z hz) H
    · have ha : S ∩ marks r (g z) ⊆ H.image Subtype.val := by
        intro i hi
        obtain ⟨hi,hj⟩ := mem_inter.mp hi
        exact mem_image.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
      exact (hm z hz).trans ((card_le_card ha).trans card_image_le)
    intro i hi
    exact (mem_filter.mp (mem_filter.mp hi).2).2
  obtain ⟨V⟩ := sample h hp hh ht
  have he : gen p ∈ V.locus := by
    apply V.identity (hh.mapped toGeneric) (by decide)
    intro z hz
    rw [to_curve,ht z (V.sub hz),map_zero]
  exact ⟨V,reduce V ((map_ne_zero_iff _ (MvPolynomial.map_injective _ injGeneric)).mpr hp)
    he hh _ le_rfl⟩
end
section
open Screen (OnCurve sees readErrors baseF shift_inj shift_ne)
open Koala73.Window (errors spanCost span_le)
theorem quote_ok {e : ℕ} (he : e+178363 ≤ S.card)
    (hd : 127607 ≤ d) (hu : d ≤ 135438) (hs : S.card+d ≤ 382938) :
    ChallisGrid7101.priced d e 18634 37268 < Sail.budget * ChallisGrid7101.level d := by
  have hr : 3*(e+1) ≤ 5*(178363-d) := by omega
  have ht : 9*(e*e)+18*e+9 ≤ 25*ChallisGrid7101.level d := by
    calc
      _ = 3*(e+1)*(3*(e+1)) := by ring
      _ ≤ 5*(178363-d)*(5*(178363-d)) := Nat.mul_le_mul hr hr
      _ = 25*ChallisGrid7101.level d := by unfold ChallisGrid7101.level; ring
  have hh := span_le e
  have hp : 0 < ChallisGrid7101.level d := by
    unfold ChallisGrid7101.level
    exact Nat.mul_pos (by omega) (by omega)
  unfold ChallisGrid7101.priced ChallisGrid7101.price Sail.budget
  omega
end
section
open Sail
variable {V : Cloud g t} {i : Sail.J} {p : Series}
theorem exclude (h : Regular V i p) (hg : Packet r g t d) (hp : Present r g t S)
    (hd : 127607 ≤ d) (hu : d ≤ 135438) (hs : S.card+d ≤ 382938) : False := by
  let G := fun j => reader h j j
  have hv : Screen.OnCurve (atJet g) g V.labels (gate i p) G d :=
    fun _ hz _ hj => reader_apply h le_rfl (hj.trans_lt (by omega)) hz
  have hx (z : K) : atJet g z 0 = toGeneric (g z) := by
    change toGeneric (jet g z 0) = _
    rw [jet0]
  obtain ⟨e,he,q,hn,hq,hw⟩ := ChallisGrid7101.capture hg hp (by omega) V.sub
    hv (has_live h) (varied h) 0 hx V.locus V.prime (fun hy _ hz => V.on hy hz)
  have hc : Bound (ChallisGrid7101.priced d e 18634 37268) q := by
    intro k
    exact hw (cost k) 18634 37268 (by unfold cost colour; split <;> simp [wt]) (gate_cost h k)
      (fun _ _ => reader_cost h le_rfl k)
  obtain ⟨Q,hQ,hgQ⟩ := lift_cost hc V.c
  have hm := V.dense.graph_mod V.one_lt V.large Q
  rw [hgQ] at hm
  have hpos : 0 < ChallisGrid7101.level d := by
    unfold ChallisGrid7101.level
    exact Nat.mul_pos (by omega) (by omega)
  apply hn
  have hr : Q ∈ V.P := by
    refine V.dense.impose_relative V.pay_pos hpos hm ?_ ?_
    · intro x hu'
      obtain ⟨z,hz,y,rfl,hh⟩ := V.labelled x hu'
      change pull wt V.c q ∈ (thick (segPoint group y) (ChallisGrid7101.level d)).comap (lineLift group)
      refine seg_back_thick (b:=group) (x:=y) (n:=ChallisGrid7101.level d) (thick_pull wt V.c y ?_)
      rw [hh]
      exact hq z hz
    · exact_mod_cast hQ.trans_lt (quote_ok he hd hu hs)
  change lineLift group (pull wt V.c q) ∈ V.P
  simpa only [sub_sub_cancel] using V.P.sub_mem hr hm
theorem grid (hg : Packet r g t d) (hp : Present r g t S)
    (hd : 127607 ≤ d) (hu : d ≤ 135438) : 382938 < S.card+d := by
  by_contra! hs
  obtain ⟨V,i,p,h⟩ := shortened hg hp hd hu hs
  exact Hemlock7101.exclude h hg hp hd hu hs
end
end Koala73.Slices.Orbit.Sail.Hemlock7101
end
end
