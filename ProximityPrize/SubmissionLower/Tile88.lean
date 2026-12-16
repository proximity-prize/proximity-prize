import ProximityPrize.SubmissionLower.Pair88

/-! A rectangle of admissible forced shapes is covered by one price, or by
two disjoint subrectangles. The lower t bound includes j−2b. -/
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

inductive Deal
 | flat (d:ℕ)
 | slice (v:ℕ) (mix:Bool) (s n a b c e f h:ℕ) (pairs:List Phase93)

def payCheck88 (u stop:ℕ) (x y:Shape) (g:Tag) : Deal → Bool
 | .flat d => if d=0 then spend u stop g 0 ⟨0,0,0⟩ ⟨0,0,0⟩ else spend u stop g d x y
 | .slice v mix s n a b c e f h qs =>
   (if mix then decide (y.b≤x.j) else true) &&
   testPrice88 430 3 u v stop g x y mix s n a b c &&
   testPrice88 413 14 u v stop g x y mix s n e f h &&
   phases93 u stop v x y u qs

inductive Tiles
 | tile (g:Tag) (k s z:ℕ) (deal:Deal)
 | sb (p:ℕ) (l r:Tiles)
 | st (q:ℕ) (l r:Tiles)
 | void

def coverCheck88 (u stop j:ℕ):ℕ → ℕ → ℕ → ℕ → Tiles → Bool
 | bx,Bx,tx,Tx,.tile g k s z deal =>
   let L:=max tx (j-2*Bx)
   testCurve 430 3 (cost87 (stop+1) g.root bx j L Tx) k s z &&
   payCheck88 u stop ⟨bx,j,L⟩ ⟨Bx,j,Tx⟩ g deal
 | bx,Bx,tx,Tx,.sb p l r => coverCheck88 u stop j bx p tx Tx l && coverCheck88 u stop j (p+1) Bx tx Tx r
 | bx,Bx,tx,Tx,.st q l r => coverCheck88 u stop j bx Bx tx q l && coverCheck88 u stop j bx Bx (q+1) Tx r
 | bx,Bx,tx,Tx,.void => decide (Bx<bx ∨ Tx<tx ∨ 2*Bx+Tx<j)

variable {cap u v stop:ℕ} {f:GenJets} {x y:Shape}


theorem Pressure.conclude (P:D.Pressure J cap)
    (all:D.AllOpen88 J u) (hf:Irreducible f) (hp:(shape4 f).b<K1.p) (hw:norm89 u≤weight f)
    (common:∀ W∈layer D.data J (stop+1),f∣W)
    (hx:InBox x (shape4 f)) (hy:InBox (shape4 f) y) (hj:x.j=(shape4 f).j)
    {g:Tag} (chart:Chart85 D.data g.root) {d:Deal} (good:payCheck88 u stop x y g d=true):
    D.paid.card≤cap:=by
  cases d with
  | flat d =>
    rw [payCheck88] at good
    split at good
    · exact P.success all chart good
    exact P.regular all chart hf hp hw common hx hy good
  | slice v mix s n a b c e f' h qs =>
    rw [payCheck88] at good
    simp only [Bool.and_eq_true] at good
    obtain ⟨⟨⟨hmix,tx⟩,ty⟩,pair⟩:=good
    by_contra bad
    have first:=P.relay bad all hf hp hw common hx hy hj pair
    have blend:mix=true → (shape4 f).b≤(shape4 f).j:=by
      intro h
      simp only [h,ite_true] at hmix
      exact hy.1.trans ((of_decide_eq_true hmix).trans_eq hj)
    exact bad (P.rejected all first chart hf hp hw hx hy hj blend common tx ty)

theorem Pressure.covered (P:D.Pressure J cap)
    (all:D.AllOpen88 J u) (hf:Irreducible f) (hp:(shape4 f).b<K1.p) (hw:norm89 u≤weight f)
    (common:∀ W∈layer D.data J (stop+1),f∣W)
    {b B t T:ℕ} (lb:b≤(shape4 f).b) (ub:(shape4 f).b≤B)
    (lt:t≤(shape4 f).t) (ut:(shape4 f).t≤T)
    {tiles:Tiles} (good:coverCheck88 u stop (shape4 f).j b B t T tiles=true):
    D.paid.card≤cap:=by
  have tight:=(index_range f).1
  induction tiles generalizing b B t T with
  | tile g k s z d =>
    rw [coverCheck88,Bool.and_eq_true] at good
    have hL:max t ((shape4 f).j-2*B)≤(shape4 f).t:=by omega
    have h:=chartByCurve88 D.data P.src.down P.src.box P.src.count D.height P.layerWide
      P.src.supply hf hp common lb rfl hL ut good.1
    exact P.conclude all hf hp hw common
      (x:=⟨b,(shape4 f).j,max t ((shape4 f).j-2*B)⟩) (y:=⟨B,(shape4 f).j,T⟩)
      ⟨lb,le_rfl,hL⟩ ⟨ub,le_rfl,ut⟩ rfl h good.2
  | sb p l r A ih₂ =>
    rw [coverCheck88,Bool.and_eq_true] at good
    rcases Nat.lt_or_ge p (shape4 f).b with h|h
    · exact ih₂ h ub lt ut good.2
    exact A lb h lt ut good.1
  | st q l r A ih₂ =>
    rw [coverCheck88,Bool.and_eq_true] at good
    rcases Nat.lt_or_ge q (shape4 f).t with h|h
    · exact ih₂ lb ub h ut good.2
    exact A lb ub lt h good.1
  | void =>
    rw [coverCheck88] at good
    have:=of_decide_eq_true good
    omega


end Retained
end
end Koala6979.Proof07

