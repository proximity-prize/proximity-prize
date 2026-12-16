import ProximityPrize.SubmissionLower.Charging86
import ProximityPrize.SubmissionLower.Packs86

/-! A common obstructing polynomial contributes many copies to the
chosen equation. Charge these copies by their own surface and price
the rest against the global chart. The two possible affine prices
cover both orientations of the residual degree chamber. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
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


def Allow86 (B:Shape) (r cap:ℕ):Prop:=
  1920*444*(gate+1) ≤ 1920*r*(cap+1) +
    min (floorV.b*(32160-B.b)+floorV.j*(13920-B.j)) (floorX*(32160-B.b)+floorL*(13920-B.j))

structure Route86 (D:Retained hm) (J:Columns) (W:GenJets) (r cap:ℕ):Prop where
  hn:W≠0
  ho:OnAll D.data r W
  hw:InBox (shape4 W) bank
  ready:D.Modest86 W
  bill:Allow86 (shape4 W) r cap
  force:∀ f:GenJets, Irreducible f → 335 ≤ weight f → ∀ u:ℕ, u ≤ 406 →
    (∀ Q∈layer D.data J (u+1),f∣Q) → f^(428-u) ∣ W

theorem Allow86.mono {B C:Shape} {r c t:ℕ} (h:Allow86 B r c)
    (hx:InBox C B) (hc:c≤t) : Allow86 C r t:=by
  simp only [Allow86,floorV,floorL,floorX] at h ⊢
  refine h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.succ_le_succ hc)) ?_)
  unfold InBox at hx
  omega

variable {r cap u stop:ℕ}

private theorem budget86 (rt:D.Route86 J W r cap) (u:ℕ) (g:Tag) (v:Shape)
    (hv:v=v1 u g ∨ v=v2 u g) :
    dot v (shape4 W) + 1920*u*444*(gate+1) ≤
      dot v bank + 1920*u*r*(cap+1):=by
  have ha:=Nat.mul_le_mul_left u rt.bill
  let B:=shape4 W
  have hb:B.b ≤ 32160:=rt.hw.1
  have hj:B.j ≤ 13920:=rt.hw.2.1
  have ht:B.t ≤ 4320:=rt.hw.2.2
  have h₁ : v.b*B.b + v.b*(32160-B.b) = v.b*32160:=by rw [←mul_add,Nat.add_sub_of_le hb]
  have h₂ : v.j*B.j + v.j*(13920-B.j) = v.j*13920:=by rw [←mul_add,Nat.add_sub_of_le hj]
  have h₃ : v.t*B.t ≤ v.t*4320:=Nat.mul_le_mul_left _ ht
  have hh : u*min (floorV.b*(32160-B.b)+floorV.j*(13920-B.j)) (floorX*(32160-B.b)+floorL*(13920-B.j))
      ≤ v.b*(32160-B.b)+v.j*(13920-B.j):=by
    rcases hv with rfl|rfl
    · refine (Nat.mul_le_mul_left _ (min_le_left _ _)).trans ?_
      rw [mul_add,←mul_assoc,←mul_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_right _ _))
        (Nat.mul_le_mul_right _ (le_max_right _ _))
    refine (Nat.mul_le_mul_left _ (min_le_right _ _)).trans ?_
    rw [mul_add,←mul_assoc,←mul_assoc]
    exact Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ (le_max_left _ _))
  have he:1920*u*444*(gate+1)=u*(1920*444*(gate+1)):=by ring
  have he':1920*u*r*(cap+1)=u*(1920*r*(cap+1)):=by ring
  rw [he,he']
  clear hv
  rw [mul_add u (1920*r*(cap+1))] at ha
  have hh' : dot v B + (v.b*(32160-B.b)+v.j*(13920-B.j)) ≤ dot v bank:=by
    clear * - h₁ h₂ h₃
    simp only [dot,bank]
    omega
  have aux {a b c d e f:ℕ} (p:c ≤ d+e) (q:e ≤ f) (z:a+f ≤ b) : a+c ≤ b+d:=by clear * - p q z;omega
  exact aux ha hh hh'

private theorem product86 (f R:GenJets) (d:ℕ) (hn:f≠0) (hr:R≠0) (v:Shape) :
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

theorem use_spend86 (rt:D.Route86 J W r cap)
    {g:Tag} {d:ℕ} {x y:Shape} {f R:GenJets} (hn:f≠0) (hr:R≠0) (eq:W=f^d*R)
    (hx:InBox x (shape4 f))
    (charge:d*(1920*u*mass D.data D.T f) ≤ (if d=0 then 0 else d*Pass86.direct y (decide (x.t=0))))
    (spent:spend u stop g d x y=true)
    (paid:1920*u*mass D.data D.T R ≤ dot (v1 u g) (shape4 R) ∨
      1920*u*mass D.data D.T R ≤ dot (v2 u g) (shape4 R)):
    D.paid.card ≤ cap:=by
  have hw:r*D.paid.card ≤ mass D.data D.T W:=by
    rw [D.paid_card,mul_sum]
    exact sum_le_sum fun P hP =>Nat.mul_le_mul_right _ (D.data.order P hP r _ rt.hn (rt.ho P hP))
  let fee:=if d=0 then 0 else d*Pass86.direct y (decide (x.t=0))
  have aux (v:Shape) (hv:v=v1 u g ∨ v=v2 u g)
      (hp:dot v bank + fee < 1920*u*444*(gate+1) + d*dot v x)
      (hrm:1920*u*mass D.data D.T R ≤ dot v (shape4 R)) : D.paid.card ≤ cap:=by
    have hb:=budget86 rt u g v hv
    have hd:=Nat.mul_le_mul_left d (dot_mono86 (v:=v) (w:=v) ⟨le_rfl,le_rfl,le_rfl⟩ hx)
    obtain ⟨hm,hv'⟩:=product86 (D:=D) f R d hn hr v
    rw [←eq] at hm hv'
    have hm':1920*u*r*D.paid.card ≤ d*(1920*u*mass D.data D.T f)+1920*u*mass D.data D.T R:=by
      rw [mul_assoc (1920*u) r]
      refine (Nat.mul_le_mul_left _ hw).trans ?_
      rw [hm,mul_add,mul_left_comm (1920*u) d]
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a:=1920*u*r)
    change 1920*u*r*D.paid.card < 1920*u*r*(cap+1)
    change d*(1920*u*mass D.data D.T f) ≤ fee at charge
    omega
  have hs:=of_decide_eq_true spent
  exact paid.elim (aux _ (Or.inl rfl) hs.2.2.1) (aux _ (Or.inr rfl) hs.2.2.2)

theorem advance86 (src:D.Source86 J) (rt:D.Route86 J W r cap)
    (esc:D.Open86 J W u) (hs:stop ≤ 406)
    (rd:Ready u stop 0 (13920/(444-stop)+1)) :
    D.paid.card ≤ cap ∨ D.Open86 J W (stop+1):=by
  by_cases h:D.Open86 J W (stop+1)
  · exact Or.inr h
  left
  unfold Open86 at h
  push Not at h
  obtain ⟨f,hf,hdv,hw,common⟩:=h
  have hb:=Proof05.box_trans (Proof05.box_dvd rt.hn hdv) rt.hw
  have hp:(shape4 f).b<K1.p:=hb.1.trans_lt (by decide :bank.b<K1.p)
  have hl:=losses_of_prime_cases D.data src.down src.box D.height src.cases
    (show 444<766 by decide)
  have hu:(shape4 f).j<13920/(444-stop)+1:=by
    obtain ⟨V,hY,hY0⟩:=has450_86 D.data src.count hl src.supply
    have he:444+1-(stop+1)=444-stop:=by omega
    have hd:=forced_power D.data src.down src.box hf hp common 444 V hY
    rw [he] at hd
    have hj: (shape4 (f^(444-stop))).j ≤ 13920:=
      (Proof05.box_trans (Proof05.box_dvd hY0 hd)
        (mem_box4Submodule_iff.mp (layer_box D.data src.box 444 hY) :
          InBox (shape4 V) bank)).2.1
    have hpw (t:ℕ) : (shape4 (f^t)).j=t*(shape4 f).j:=by
      induction t with
      | zero => simp [shape4,MvPolynomial.weightedTotalDegree,MvPolynomial.support_one]
      | succ t ih =>
        rw [pow_succ,(shape4_mul_eq (pow_ne_zero t hf.ne_zero) hf.ne_zero).2.1,ih,Nat.succ_mul]
    rw [hpw] at hj
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by omega:0<444-stop)).mpr
      ((Nat.mul_comm _ _).trans_le hj))
  obtain ⟨cp⟩:=rd (shape4 f) ⟨hb.1,jbound86 f,(index_range f).2,hw⟩ (Nat.zero_le _) hu
  have chart:=chartByTest87 D.data src.down src.box src.count D.height hl src.supply hf hp common
    cp.l.1 cp.index cp.l.2.2 cp.h.2.2 cp.test
  have t:=of_decide_eq_true cp.paid
  have le:cp.d ≤ 428-stop:=by have:=t.2.1;omega
  obtain ⟨R,hR⟩:=(pow_dvd_pow f le).trans (rt.force f hf hw stop hs common)
  have hn:R≠0:=fun z => rt.hn (by rw [hR,z,mul_zero])
  have hd:R ∣ W:=by rw [hR];exact dvd_mul_left _ _
  have small:D.Modest86 R:=fun q hq hq' => rt.ready q hq (hq'.trans hd)
  have op:D.Open86 J R u:=fun q hq hq' => esc q hq (hq'.trans hd)
  obtain ⟨hp',ht'⟩:=Pass86.valid cp.g
  have hpR:=affine86 src hn small op (g:=cp.g) chart hp' ht' (Pass86.pack cp.g)
  refine use_spend86 rt hf.ne_zero hn hR cp.l ?_ cp.paid hpR
  by_cases h0:cp.d=0
  · simp [h0]
  have he:(shape4 f).t=0 ↔ cp.lower.t=0:=by
    have:=cp.l.2.2
    have:=cp.h.2.2
    have:=t.1
    omega
  simp only [ite_eq_right h0,←he]
  exact Nat.mul_le_mul_left _ (direct86 src hf hp (esc f hf hdv hw) cp.h)

end Retained
end
end Koala6979.Proof07
