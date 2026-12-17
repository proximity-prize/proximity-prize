import ProximityPrize.SubmissionLower.Pressure88

/-! A successful chart charges the simultaneous row. If a distinguished
factor is sufficiently inexpensive, first remove its forced copies and
charge the residual row separately. -/
set_option autoImplicit false
set_option Elab.async false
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

variable {cap u v d stop:ℕ} {f R:GenJets}

private theorem addPrepaid93 {u:ℕ} (sp:Proof05.SplitAt (norm89 u) W H n a)
    (hn:W≠0) (sm:D.Small93 (norm89 u) W) (v:Shape)
    (small:∀ x, u*dot floorV x ≤ dot v x)
    (big:1920*u*mass D.data D.T H ≤ dot v (shape4 H)) :
    1920*u*mass D.data D.T W ≤ dot v (shape4 W):=by
  have ha (i:ℕ) (hi:i∈range n):1920*u*mass D.data D.data.T (a i) ≤ dot v (shape4 (a i)):=by
    obtain ⟨hir,hlt⟩:=sp.small i hi
    have hd:a i ∣ W:=by
      rw [sp.eq]
      exact (dvd_prod_of_mem a hi).trans (dvd_mul_left _ _)
    have hw:weight (a i)<(norm89 u):=lt_of_not_ge (fun h => hlt (Or.inl h))
    rw [mul_comm 1920 u,mul_assoc]
    exact (Nat.mul_le_mul_left u (sm (a i) hir hd hw).1).trans (small _)
  have nz:H*(∏ i ∈ range n, a i)≠0:=sp.eq ▸ hn
  obtain ⟨h₁,h₂⟩:=mul_ne_zero_iff.mp nz
  have hm:mass D.data D.data.T W = mass D.data D.T H + ∑ i∈range n,mass D.data D.T (a i):=by
    rw [sp.eq,mass_mul D.data D.additive h₁ h₂,mass_prod D.data D.additive _ _ h₂]
    rfl
  change 1920*u*mass D.data D.data.T W ≤ _
  rw [hm,mul_add,mul_sum]
  refine (Nat.add_le_add big (sum_le_sum ha)).trans ?_
  obtain ⟨hb,hj,ht⟩:=sp.debit hn
  simp only [dot,hb,hj,ht,sum_add_distrib,←mul_sum,mul_add]
  omega

theorem affine93 (src:D.Source86 J) {u:ℕ} {g:Tag}
    (hn:W≠0) (sm:D.Small93 (norm89 u) W) (esc:∀ f:GenJets, Irreducible f → f∣W → norm89 u≤weight f → ∃ Q∈layer D.data J u, ¬f∣Q)
    (hg:Chart85 D.data g.root) (hp:g.root.b<K1.p) (ht:g.root.t<K1.p)
    (pack:Solve12.Tight.Packing g.root g.vector) :
    1920*u*mass D.data D.T W ≤ dot (v1 u g) (shape4 W):=by
  obtain ⟨H,n,a,sp⟩:=Proof05.split_at (norm89 u) hn
  have dvd:H∣W:=by rw [sp.eq];exact dvd_mul_right _ _
  have openH:D.Free86 J H u:=by
    intro f hf hd
    refine esc f hf (hd.trans dvd) ?_
    exact (sp.large _ hf hd).resolve_right (by intro h;exact (norm_pos u).2 h.1)
  have nz:H≠0:=fun z => hn (by rw [sp.eq,z,zero_mul])
  have raw:=raw89 src nz openH hg hp ht pack
  have fit:InBox g.vector (v1 u g):=⟨le_max_left _ _,le_max_left _ _,le_rfl⟩
  have hv:=raw.trans (dot_mono86 fit ⟨le_rfl,le_rfl,le_rfl⟩)
  refine addPrepaid93 sp hn sm _ ?_ ?_
  · intro x
    unfold dot
    rw [mul_add,mul_add,←mul_assoc,←mul_assoc,←mul_assoc]
    exact Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_right _ (le_max_right _ _))
      (Nat.mul_le_mul_right _ (le_max_right _ _)))
      (by simp [floorV])
  exact hv

theorem Pressure.closed (P:D.Pressure J cap) (all:D.AllOpen88 J u)
    {g:Tag} (chart:Chart85 D.data g.root)
    (fn:f≠0) (cop:IsRelPrime f P.H)
    (force:∀ W∈layer P.E J P.r,f^d∣W)
    {x:Shape} (hx:InBox x (shape4 f)) {charge:ℕ}
    (fp:d*(u*D.fee88 f) ≤ d*charge)
    (first:dot (v1 u g) bank + d*charge < 1920*u*399*(gate+1) + d*dot (v1 u g) x)
    (second:dot (v1 u g) bank + d*charge < 1920*u*399*(gate+1) + d*dot (v1 u g) x):
    D.paid.card ≤ cap:=by
  by_contra! bad
  obtain ⟨W,hW,hn⟩:=P.pivot
  obtain ⟨V,hV⟩:=P.factor _ W hW
  have hd:=force W hW
  rw [hV] at hd
  obtain ⟨R,hR⟩:=cop.pow.dvd_of_dvd_mul_left hd
  rw [hR] at hV
  have hr:R≠0:=fun z => hn (by rw [hV,z,mul_zero,mul_zero])
  have hw:InBox (shape4 W) bank:=mem_box4Submodule_iff.mp (layer_box P.E P.src.box _ hW)
  have dvd:R∣W:=by rw [hV];exact (dvd_mul_left _ _).trans (dvd_mul_left _ _)
  have box:=Proof05.box_trans (Proof05.box_dvd hn dvd) hw
  have opens:∀ f:GenJets, Irreducible f → f∣R → norm89 u≤weight f → ∃ Q∈layer D.data J u, ¬f∣Q:=by
    intro q hq hdiv
    exact all.1 q hq ((Proof05.box_dvd hr hdiv).1.trans_lt (box.1.trans_lt (by decide:bank.b<K1.p)))
  have paid:=affine93 P.src hr (all.2 R hr box) opens chart g.rb g.rt g.packing
  have aux (z:Shape) (cover:Covered88 u z)
      (cost:dot z bank + d*charge < 1920*u*399*(gate+1) + d*dot z x)
      (quote:1920*u*mass D.data D.T R ≤ dot z (shape4 R)):False:=by
    have pr:u*(d*D.fee88 f+D.fee88 R) ≤ d*charge+dot z (shape4 R):=by
      rw [mul_add,mul_left_comm u d]
      refine Nat.add_le_add fp ?_
      simpa only [fee88,mul_comm 1920 u,mul_assoc] using quote
    have he:=P.exceeds bad hW hn fn hr hV hx cover pr
    unfold Exceed at he
    rw [multV_dot,multV_dot] at he
    have bound:=dot_mono86 (v:=z) (w:=z) ⟨le_rfl,le_rfl,le_rfl⟩ hw
    apply (Nat.mul_lt_mul_of_pos_left cost (by have:=P.height;omega:0<P.r)).not_ge
    calc
      _ = P.r*(u*1920*399*(gate+1)) + d*(P.r*dot z x):=by ring
      _ ≤ d*(P.r*charge) + P.r*dot z (shape4 W):=he
      _ ≤ d*(P.r*charge) + P.r*dot z bank:=by gcongr
      _ = _:=by ring
  exact aux _ (earns88 (l:=floorV) (le_max_right _ _) (le_max_right _ _)
      (fun _ _=>min_le_left _ _)) first paid

theorem Pressure.success (P:D.Pressure J cap) (all:D.AllOpen88 J u)
    {g:Tag} (chart:Chart85 D.data g.root) (spent:spend u stop g 0 ⟨0,0,0⟩ ⟨0,0,0⟩=true) :
    D.paid.card ≤ cap:=by
  have t:=of_decide_eq_true spent
  refine P.closed all chart (f:=1) one_ne_zero isRelPrime_one_left
    (d:=0) (by intro W _;simp) (x:=⟨0,0,0⟩) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
    (charge:=0) (by simp) ?_ ?_
  · simpa using t.2.2.1
  · simpa using t.2.2.2

theorem Pressure.regular (P:D.Pressure J cap) (all:D.AllOpen88 J u)
    {g:Tag} (chart:Chart85 D.data g.root)
    (hf:Irreducible f) (hp:(shape4 f).b<K1.p) (hbig:norm89 u ≤ weight f)
    (common:∀ W∈layer D.data J (stop+1),f∣W)
    {x y:Shape} (hx:InBox x (shape4 f)) (hy:InBox (shape4 f) y)
    (spent:spend u stop g d x y=true) : D.paid.card ≤ cap:=by
  have t:=of_decide_eq_true spent
  have le:d ≤ P.r+1-(stop+1):=by have:=P.height;have:=t.2.1;omega
  have force:∀ W∈layer P.E J P.r,f^d∣W:=by
    intro W hW
    exact (pow_dvd_pow f le).trans
      (forced_power D.data P.src.down P.src.box hf hp common P.r W (P.sub _ hW))
  let C:=Pass86.direct y (decide (x.t=0))
  refine P.closed all chart hf.ne_zero (P.rel hf ((norm_pos u).1.trans hbig)).symm force hx (charge:=C) ?_ ?_ ?_
  · by_cases h0:d=0
    · simp [h0]
    have he:(shape4 f).t=0 ↔ x.t=0:=by
      have:=hx.2.2
      have:=hy.2.2
      have:=t.1
      omega
    apply Nat.mul_le_mul_left _
    have ha:=direct86 P.src hf hp (all.1 f hf hp hbig) hy
    simpa only [C,fee88,mul_comm 1920 u,mul_assoc,he] using ha
  · by_cases hz:d=0 <;> simpa [C,hz] using t.2.2.1
  · by_cases hz:d=0 <;> simpa [C,hz] using t.2.2.2

end Retained
end
end Koala6979.Proof07

