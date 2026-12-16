import ProximityPrize.SubmissionLower.Charging86
import ProximityPrize.SubmissionLower.Rent89
import ProximityPrize.SubmissionLower.Shrunk88
import ProximityPrize.SubmissionLower.Aug88

/-! Charges in the two row families use a common unit. A paid head is
removed before the local multiplicities are summed, and the degrees it
used are credited against its head price. -/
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

def fee88 (D:Retained hm) (W:GenJets):ℕ:=1920*mass D.data D.T W

def Modest88 (D:Retained hm) (W:GenJets):Prop:=
  ∀ f:GenJets, Irreducible f → f∣W → weight f<335 →
    D.fee88 f ≤ dot tilted (shape4 f)

/-- The irreducibles discharged by early companions can be removed
from the obstructing class permanently. The next interval has a higher
weight minimum for both of the obstruction tests. -/
def norm89 (u:ℕ):ℕ:=if 390≤u then 412 else if 380≤u then 406 else if 370≤u then 401 else if 361≤u then 396 else if 349≤u then 389 else if 337≤u then 382 else if 321≤u then 373 else if 299≤u then 360 else 335

theorem norm_pos (u:ℕ):335≤norm89 u ∧ norm89 u≠350:=by
  unfold norm89;split_ifs <;> decide
theorem norm_succ (u:ℕ):norm89 u ≤ norm89 (u+1):=by
  unfold norm89;split_ifs <;> omega
theorem norm_anti:Monotone norm89:=monotone_nat_of_le_succ norm_succ

def Small93 (D:Retained hm) (m:ℕ) (W:GenJets):Prop:=
  ∀ f:GenJets, Irreducible f → f∣W → weight f<m →
    D.fee88 f ≤ dot floorV (shape4 f) ∧ D.fee88 f ≤ dot tilted (shape4 f)

def AllOpen88 (D:Retained hm) (J:Columns) (u:ℕ):Prop:=
  (∀ f:GenJets,Irreducible f → (shape4 f).b<K1.p → norm89 u ≤ weight f →
    ∃ Q∈layer D.data J u, ¬f∣Q) ∧
  ∀ W:GenJets,W≠0 → InBox (shape4 W) bank → D.Small93 (norm89 u) W

def Others88 (D:Retained hm) (J:Columns) (a u:ℕ) (f:GenJets):Prop:=
  ∀ g:GenJets,Irreducible g → (shape4 g).b<K1.p → norm89 a ≤ weight g → ¬f∣g →
    ∃ Q∈layer D.data J u, ¬g∣Q

structure Pressure (D:Retained hm) (J:Columns) (cap:ℕ) where
  src:D.Source86 J
  E:Surfaces GenericField Surface
  H:GenJets
  r:ℕ
  sh:ℕ
  mode:(r=430 ∧ sh=3) ∨ (r=413 ∧ sh=14)
  loss:Losses (ranks E J) r
  wide:Losses (ranks E J) 765
  supply:∃ t, SM86 - sh*supportSize ≤ prefixMass (ranks E J) t
  sub:∀ k,layer E J k ≤ layer D.data J k
  ne:H≠0
  avoid:∀ P∈D.T,H∉P
  prior:weight H < 335
  factor:∀ k,∀ W∈layer E J k,H^k ∣ W
  rule:Budget88 (shape4 H).b (shape4 H).j r cap
  small:∀ W:GenJets,W≠0 → InBox (shape4 W) bank → D.Modest86 W ∧ D.Modest88 W

variable {cap u v k:ℕ} {f R:GenJets}

theorem Pressure.height (P:D.Pressure J cap):413≤P.r ∧ P.r≤430:=by
  rcases P.mode with h|h <;>omega

theorem Pressure.pivot (P:D.Pressure J cap):∃ W∈layer P.E J P.r,W≠0:=by
  by_contra! h
  have he:layer P.E J P.r = ⊥:=eq_bot_iff.mpr h
  have h0:(ranks P.E J) P.r = 0:=by rw [ranks,he,finrank_bot]
  refine test_bad88 (c:=ranks P.E J) (k:=P.r) (z:=0) (s:=1)
    (ranks_anti P.E J) ((ranks_zero P.E J).trans P.src.count)
    P.loss P.supply (fun _ _ => le_rfl) ?_
  simp only [test88, Nat.zero_mul, Nat.add_zero, h0, sum86]
  rcases P.mode with h|h <;> rw [h.1,h.2] <;> decide

theorem Pressure.rel (P:D.Pressure J cap) (hf:Irreducible f) (hw:335≤weight f) :
    IsRelPrime P.H f:=by
  apply IsRelPrime.symm
  apply hf.isRelPrime_iff_not_dvd.mpr
  intro hd
  have h:=Proof05.box_dvd P.ne hd
  have hp:=P.prior
  unfold weight at *
  unfold InBox at h
  omega

theorem product88 (f R:GenJets) (d:ℕ) (hn:f≠0) (hr:R≠0) (v:Shape) :
    mass D.data D.T (f^d*R)=d*mass D.data D.T f+mass D.data D.T R ∧
    dot v (shape4 (f^d*R))=d*dot v (shape4 f)+dot v (shape4 R):=by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',mul_assoc]
    have hn':f^d*R≠0:=mul_ne_zero (pow_ne_zero d hn) hr
    have hh:=mass_mul D.data D.additive hn hn'
    obtain ⟨hb,hj,ht⟩:=shape4_mul_eq hn hn'
    constructor
    · change mass D.data D.data.T _ = _
      rw [hh,show mass D.data D.data.T (f^d*R)=_ from ih.1,Nat.succ_mul]
      change mass D.data D.T f+(d*mass D.data D.T f + mass D.data D.T R) = _
      omega
    · rw [Nat.succ_mul]
      have h:=ih.2
      simp only [dot,mul_add,hb,hj,ht] at h ⊢
      omega


def multV88 (r:ℕ) (v:Shape):Shape:=⟨r*v.b,r*v.j,r*v.t⟩

theorem multV_dot (r:ℕ) (v y:Shape):dot (multV88 r v) y = r*dot v y:=by
  simp only [dot,multV88,mul_add,mul_assoc]

def Covered88 (u:ℕ) (v:Shape):Prop:=
  ∀ x:Shape,u*rent88 x.b x.j ≤ dot v x

theorem earns88 {z l:Shape} (hx:u*l.b ≤ z.b) (hy:u*l.j ≤ z.j)
    (hle:∀ b j,rent88 b j ≤ l.b*b+l.j*j) : Covered88 u z:=by
  intro x
  refine (Nat.mul_le_mul_left u (hle x.b x.j)).trans ?_
  rw [mul_add,←mul_assoc,←mul_assoc]
  exact (Nat.add_le_add (Nat.mul_le_mul_right _ hx) (Nat.mul_le_mul_right _ hy)).trans
    (Nat.le_add_right _ _)

theorem Pressure.exceeds (P:D.Pressure J cap) (bad:cap<D.paid.card)
    (hW:W∈layer P.E J k) (hn:W≠0) (hf:f≠0) (hR:R≠0) (eq:W=P.H^k*(f^n*R))
    {z x:Shape} (hx:InBox x (shape4 f)) {charge:ℕ} (cover:Covered88 u z)
    (price:u*(n*D.fee88 f + D.fee88 R) ≤ n*charge + dot z (shape4 R)) :
    Exceed (multV88 P.r z) x (shape4 W) k n (u*1920*430*(gate+1)) (P.r*charge):=by
  have on:OnAll D.data k W:=((mem_layer D.data).mp (P.sub k hW)).2
  rw [eq] at on
  have localOrder:=onAll_cancel D.data P.avoid on
  have nr:f^n*R ≠0:=mul_ne_zero (pow_ne_zero n hf) hR
  have hw:k*(cap+1) ≤ mass D.data D.T (f^n*R):=by
    refine (Nat.mul_le_mul_left k bad).trans ?_
    rw [D.paid_card,mul_sum]
    exact sum_le_sum fun i hi =>Nat.mul_le_mul_right _ (D.data.order i hi k _ nr (localOrder i hi))
  obtain ⟨hm,hz⟩:=product88 (D:=D) f R n hf hR z
  have htop:=(product88 (D:=D) P.H (f^n*R) k P.ne nr z).2
  rw [←eq,hz] at htop
  have hlim:=P.rule
  unfold Budget88 at hlim
  have hpaid:k*(u*1920)*(cap+1) ≤ n*charge + dot z (shape4 R):=by
    refine le_trans ?_ price
    rw [hm] at hw
    unfold fee88
    calc
      _ = u*1920*(k*(cap+1)):=by ring
      _ ≤ u*1920*(n*mass D.data D.T f+mass D.data D.T R):=Nat.mul_le_mul_left _ hw
      _ = _:=by ring
  unfold Exceed
  rw [multV_dot,multV_dot,htop]
  have hv:=cover (shape4 P.H)
  have hlo:=dot_mono86 (v:=z) (w:=z) ⟨le_rfl,le_rfl,le_rfl⟩ hx
  calc
    _ = k*u*(1920*430*(gate+1)) + P.r*(n*dot z x):=by ring
    _ ≤ k*u*(1920*P.r*(cap+1) + P.r*rent88 (shape4 P.H).b (shape4 P.H).j) +
        P.r*(n*dot z (shape4 f)):=
      Nat.add_le_add (Nat.mul_le_mul_left _ hlim) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlo))
    _ = P.r*(k*(u*1920)*(cap+1)) + P.r*(k*(u*rent88 (shape4 P.H).b (shape4 P.H).j))
        + P.r*(n*dot z (shape4 f)):=by ring
    _ ≤ P.r*(n*charge+dot z (shape4 R)) + P.r*(k*dot z (shape4 P.H)) +
        P.r*(n*dot z (shape4 f)):=by gcongr
    _ = _:=by ring


end Retained
end
end Koala6979.Proof07

