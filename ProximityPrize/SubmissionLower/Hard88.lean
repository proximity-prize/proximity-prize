import ProximityPrize.SubmissionLower.MidPay89
import ProximityPrize.SubmissionLower.Rebate88
import ProximityPrize.SubmissionLower.Chord88
import ProximityPrize.SubmissionLower.Fraction88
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

variable {cap u v d:ℕ} {f L R:GenJets} {g:Tag} {x y:Shape}

private theorem add_small88 {m:ℕ} (sp:Proof05.SplitAt m W H n a)
    (hn:W≠0) (z:Shape) {q price:ℕ}
    (small:∀ f:GenJets,Irreducible f → f∣W → weight f<m → q*D.fee88 f ≤ dot z (shape4 f))
    (big:q*(d*D.fee88 f+D.fee88 H) ≤ d*price+dot z (shape4 H)) :
    q*(d*D.fee88 f+D.fee88 W) ≤ d*price+dot z (shape4 W):=by
  have ha (i:ℕ) (hi:i∈range n):q*D.fee88 (a i) ≤ dot z (shape4 (a i)):=by
    obtain ⟨hir,hlt⟩:=sp.small i hi
    have hd:a i ∣ W:=by
      rw [sp.eq]
      exact (dvd_prod_of_mem a hi).trans (dvd_mul_left _ _)
    exact small _ hir hd (lt_of_not_ge (fun h => hlt (Or.inl h)))
  have nz:H*(∏ i ∈ range n, a i)≠0:=sp.eq ▸ hn
  obtain ⟨h₁,h₂⟩:=mul_ne_zero_iff.mp nz
  have hm:D.fee88 W = D.fee88 H + ∑ i∈range n,D.fee88 (a i):=by
    unfold fee88
    change 1920*mass D.data D.data.T W = _
    rw [sp.eq,mass_mul D.data D.additive h₁ h₂,mass_prod D.data D.additive _ _ h₂,mul_add,mul_sum]
    rfl
  rw [hm,←add_assoc,mul_add q (_+_),mul_sum]
  refine (Nat.add_le_add big (sum_le_sum ha)).trans ?_
  obtain ⟨hb,hj,ht⟩:=sp.debit hn
  simp only [dot,hb,hj,ht,sum_add_distrib,←mul_sum,mul_add]
  omega

theorem Pressure.full_charge (P:D.Pressure J cap) (all:D.AllOpen88 J u)
    (others:D.Others88 J u v f) (chart:Chart85 D.data g.root)
    (hf:Irreducible f) (hp:(shape4 f).b<K1.p) (hbig:335≤weight f)
    (hx:InBox x (shape4 f)) (hy:InBox (shape4 f) y) {mix:Bool}
    (blend:mix=true → (shape4 f).b≤(shape4 f).j)
    (hn:R≠0) (hr:InBox (shape4 R) bank) (hfree:¬f∣R) :
    D.Charged88 (pull88 u v) (program88 u v g x y (shape4 f) mix) d f R:=by
  obtain ⟨L,n,a,sp⟩:=Proof05.split_at (norm89 u) hn
  have dvd:L∣R:=by rw [sp.eq];exact dvd_mul_right _ _
  have nz:L≠0:=fun z => hn (by rw [sp.eq,z,zero_mul])
  have pair:D.Free86 J L u ∧ D.Free86 J L v:=by
    have big (q:GenJets) (hq:Irreducible q) (hd:q∣L):
        (shape4 q).b<K1.p ∧ norm89 u≤weight q ∧ ¬f∣q:=by
      have hb:=Proof05.box_trans (Proof05.box_dvd hn (hd.trans dvd)) hr
      exact ⟨hb.1.trans_lt (by decide:bank.b<K1.p),
        (sp.large _ hq hd).resolve_right (by intro h;have:=h.1;unfold norm89 at this;split at this <;>omega),
        fun e=>hfree (e.trans (hd.trans dvd))⟩
    constructor
    · exact fun q hq hd=>all q hq (big _ hq hd).1 ((by unfold norm89;split <;>omega:335≤norm89 u).trans (big _ hq hd).2.1)
    exact fun q hq hd=>others q hq (big _ hq hd).1 (big _ hq hd).2.1 (big _ hq hd).2.2
  have large:D.Charged88 (pull88 u v) (program88 u v g x y (shape4 f) mix) d f L:=by
    cases mix
    · exact plain_charge P.src all chart hf hp hbig x.t hx.2.2 hy nz pair.2
    exact combined_charge P.src all chart hf hp hbig (y:=shape4 f) ⟨le_rfl,le_rfl,le_rfl⟩ (blend rfl) nz pair.1 pair.2
  obtain ⟨modest,tilt⟩:=P.small _ hn hr
  have small (q:GenJets) (hq:Irreducible q) (hd:q∣R) (hw:weight q<norm89 u):
      D.fee88 q≤dot floorV (shape4 q) ∧ D.fee88 q≤dot tilted (shape4 q):=by
    rcases lt_or_ge (weight q) 335 with h|h
    · exact ⟨(modest q hq hd h).trans (min_le_left _ _),tilt q hq hd h⟩
    unfold norm89 at hw
    split at hw
    · rename_i hu
      have hpq:=(Proof05.box_trans (Proof05.box_dvd hn hd) hr).1.trans_lt (by decide:bank.b<K1.p)
      refine midApply89 hu P.src all hq hpq h hw (Nat.zero_le _) (Nat.zero_le _) ?_ ?_ grid_ok89
      all_goals change (shape4 q).b+5*(shape4 q).j<368 at hw;omega
    omega
  rcases large with a|b
  · left
    refine add_small88 sp hn _ ?_ a
    intro q hq hd hw
    have h: D.fee88 q ≤ dot floorV (shape4 q):=(small q hq hd hw).1
    refine (Nat.mul_le_mul_left _ h).trans ?_
    cases mix <;> exact fullA _ _ _ _
  right
  refine add_small88 sp hn _ ?_ b
  intro q hq hd hw
  cases mix
  · have h: D.fee88 q ≤ dot floorV (shape4 q):=(small q hq hd hw).1
    exact (Nat.mul_le_mul_left _ h).trans (fullA _ _ _ _)
  exact (Nat.mul_le_mul_left _ (small q hq hd hw).2).trans (fullB _ _ _ _ _ _)


theorem Pressure.hard (P:D.Pressure J cap) (bad:cap<D.paid.card)
    (all:D.AllOpen88 J u) (others:D.Others88 J u v f) (chart:Chart85 D.data g.root)
    (hf:Irreducible f) (hp:(shape4 f).b<K1.p) (hbig:335≤weight f)
    (hx:InBox x (shape4 f)) (hy:InBox (shape4 f) y) {mix:Bool}
    (blend:mix=true → (shape4 f).b≤(shape4 f).j) (k:ℕ) :
    Hard (receipt88 P.r (pull88 u v) (adjusted88 u v g x y mix)) x k f (layer P.E J k):=by
  intro W hW hn n R eq free
  have hd:=P.factor k W hW
  rw [eq] at hd
  obtain ⟨V,hV⟩:=(P.rel hf hbig).pow.dvd_of_dvd_mul_left hd
  have hdiv:V∣W:=by rw [eq,hV];exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have he:W=P.H^k*(f^n*V):=by rw [eq,hV,mul_left_comm]
  have hv:V≠0:=fun z => hn (by rw [he,z,mul_zero,mul_zero])
  have hw:InBox (shape4 W) bank:=mem_box4Submodule_iff.mp (layer_box P.E P.src.box _ hW)
  have hbox:=Proof05.box_trans (Proof05.box_dvd hn hdiv) hw
  have quote:=P.full_charge (d:=n) all others chart hf hp hbig hx hy blend hv hbox
    (fun z=>free (z.trans (by rw [hV];exact dvd_mul_left _ _)))
  have cover:=bill_covered (u:=u) (v:=v) g x y (shape4 f) mix
  apply reprice (u:=u) (v:=v) (r:=P.r) (k:=k) (d:=n) (w:=shape4 W) g mix hx hy
  rcases quote with a|b
  · exact Or.inl (P.exceeds bad hW hn hf.ne_zero hv he (x:=shape4 f) ⟨le_rfl,le_rfl,le_rfl⟩ cover.1 a)
  exact Or.inr (P.exceeds bad hW hn hf.ne_zero hv he (x:=shape4 f) ⟨le_rfl,le_rfl,le_rfl⟩ cover.2 b)

def testPrice88 (r sh u v stop:ℕ) (g:Tag) (x y:Shape) (mix:Bool)
    (span steps k s z:ℕ):Bool:=
  let book:=receipt88 r (pull88 u v) (adjusted88 u v g x y mix)
  testCurve r sh (estimate book x y.t (stop+1) span steps) k s z

theorem Pressure.rejected (P:D.Pressure J cap)
    (all:D.AllOpen88 J u) (others:D.Others88 J u v f) (chart:Chart85 D.data g.root)
    (hf:Irreducible f) (hp:(shape4 f).b<K1.p) (hbig:335≤weight f)
    (hx:InBox x (shape4 f)) (hy:InBox (shape4 f) y) (hj:x.j=(shape4 f).j) {mix:Bool}
    (blend:mix=true → (shape4 f).b≤(shape4 f).j) {stop:ℕ}
    (common:∀ W∈layer D.data J (stop+1),f∣W)
    {d₁ n₁ k₁ s₁ z₁ d₂ n₂ k₂ s₂ z₂:ℕ}
    (t1:testPrice88 435 3 u v stop g x y mix d₁ n₁ k₁ s₁ z₁=true)
    (t2:testPrice88 419 14 u v stop g x y mix d₂ n₂ k₂ s₂ z₂=true):
    D.paid.card≤cap:=by
  by_contra! bad
  have use {d n k s z:ℕ} (h:testPrice88 P.r P.sh u v stop g x y mix d n k s z=true) : False:=
    impossibleCurve P.src.down P.src.box P.src.count P.wide P.supply P.sub hf hp common
      hx.1 hj hx.2.2 hy.2.2 (fun i _=>P.hard bad all others chart hf hp hbig hx hy blend i) h
  rcases P.mode with h|h
  · exact use (d:=d₁) (n:=n₁) (k:=k₁) (s:=s₁) (z:=z₁) (by rw [h.1,h.2];exact t1)
  exact use (d:=d₂) (n:=n₂) (k:=k₂) (s:=s₂) (z:=z₂) (by rw [h.1,h.2];exact t2)


end Retained
end
end Koala6979.Proof07

