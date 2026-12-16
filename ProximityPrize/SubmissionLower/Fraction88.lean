import ProximityPrize.SubmissionLower.Blend88

/-! Price the distinguished power at the first escape order; all other
large irreducibles use the later order. For an index-dominant factor,
one quarter of the other large product can be priced along with it. -/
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

def Charged88 (D:Retained hm) (q:ℕ) (B:Bill88) (d:ℕ) (f R:GenJets):Prop:=
  q*(d*D.fee88 f + D.fee88 R) ≤ d*B.fa + dot B.a (shape4 R) ∨
  q*(d*D.fee88 f + D.fee88 R) ≤ d*B.fb + dot B.b (shape4 R)

theorem agree_charge (src:D.Source86 J) (all:D.AllOpen88 J u) (chart:Chart85 D.data g.root)
    (hf:Irreducible f) (hp:(shape4 f).b<K1.p) (hbig:norm89 u≤weight f)
    (lo:ℕ) (ht:lo≤(shape4 f).t) (hy:InBox (shape4 f) y) :
    u*D.fee88 f ≤ agree88 g y lo (shape4 f):=by
  obtain ⟨Q,hQ,hdiv⟩:=all.1 f hf hp hbig
  have esc:D.Free86 J f u:=by
    intro q hq hd
    exact ⟨Q,hQ,fun h=>hdiv ((hq.associated_of_dvd hf hd).dvd'.trans h)⟩
  have raw:u*D.fee88 f ≤ dot g.vector (shape4 f):=by
    have hc:=raw89 src hf.ne_zero esc chart g.rb g.rt g.packing
    simpa only [fee88,mul_comm 1920 u,mul_assoc] using hc
  unfold agree88
  split
  · exact raw
  rename_i h
  have hz:(shape4 f).t=0 ↔ lo=0:=by have:=hy.2.2;omega
  apply le_min raw
  simpa only [fee88,mul_comm 1920 u,mul_assoc,hz] using
    direct86 src hf hp ⟨Q,hQ,hdiv⟩ hy

theorem plain_charge (src:D.Source86 J) (all:D.AllOpen88 J u) (chart:Chart85 D.data g.root)
    (hf:Irreducible f) (hp:(shape4 f).b<K1.p) (hbig:norm89 u≤weight f)
    (lo:ℕ) (ht:lo≤(shape4 f).t) (hy:InBox (shape4 f) y)
    (hn:L≠0) (later:D.Free86 J L v) :
    D.Charged88 (pull88 u v) (directBill u v g y lo (shape4 f)) d f L:=by
  have fr:=agree_charge src all chart hf hp hbig lo ht hy
  have cc:=raw89 src hn later chart g.rb g.rt g.packing
  have row:v*D.fee88 L ≤ dot g.vector (shape4 L):=by
    simpa only [fee88,mul_comm 1920 v,mul_assoc] using cc
  have pay:pull88 u v*(d*D.fee88 f+D.fee88 L) ≤ d*(12*v*agree88 g y lo (shape4 f)) +
      12*u*dot g.vector (shape4 L):=by
    calc
      _ = d*(12*v*(u*D.fee88 f)) + 12*u*(v*D.fee88 L):=by unfold pull88;ring
      _ ≤ _:=by gcongr
  left
  exact pay.trans (Nat.add_le_add_left (rawA _ _ _ _) _)

theorem combined_charge (src:D.Source86 J) (all:D.AllOpen88 J u) (chart:Chart85 D.data g.root)
    (hf:Irreducible f) (hp:(shape4 f).b<K1.p) (hbig:norm89 u≤weight f)
    (hy:InBox (shape4 f) y) (hb:(shape4 f).b ≤ (shape4 f).j)
    (hn:L≠0) (first:D.Free86 J L u) (later:D.Free86 J L v) :
    D.Charged88 (pull88 u v) (mixBill u v g y) d f L:=by
  let R:=f^(4*d)*L
  have hr:R≠0:=mul_ne_zero (pow_ne_zero _ hf.ne_zero) hn
  have joint:D.Free86 J R u:=by
    intro q hq hd
    rcases hq.prime.dvd_or_dvd hd with h|h
    · obtain ⟨Q,hQ,hdiv⟩:=all.1 f hf hp hbig
      exact ⟨Q,hQ,fun z=>hdiv ((hq.associated_of_dvd hf (hq.prime.dvd_of_dvd_pow h)).dvd'.trans z)⟩
    exact first q hq h
  have cc:=raw86 src hn later chart g.rb g.rt g.packing
  have row:v*D.fee88 L ≤ dot g.vector (ch (shape4 L)):=by
    simpa only [fee88,mul_comm 1920 v,mul_assoc] using cc
  obtain ⟨hm,hz⟩:=product88 (D:=D) f L (4*d) hf.ne_zero hn g.vector
  have hc:=raw86 src hr joint chart g.rb g.rt g.packing
  change 1920*u*mass D.data D.T (f^(4*d)*L) ≤ _ at hc
  rw [hm] at hc
  have pay:pull88 u v*(d*D.fee88 f + D.fee88 L) ≤
      3*v*dot g.vector (ch (shape4 R))+9*u*dot g.vector (ch (shape4 L)):=by
    refine le_trans ?_ (Nat.add_le_add (Nat.mul_le_mul_left (3*v) hc) (Nat.mul_le_mul_left (9*u) row))
    exact le_of_eq (by unfold pull88 fee88;ring)
  have he:=powered88 hf.ne_zero (4*d)
  have hs:=shape4_mul_eq (pow_ne_zero (4*d) hf.ne_zero) hn
  change (shape4 R).b=_ ∧ (shape4 R).j=_ ∧ (shape4 R).t=_ at hs
  rw [he.1,he.2.1,he.2.2] at hs
  by_cases hj:(shape4 R).j ≤ (shape4 R).b
  · left
    have hl:(shape4 L).j ≤ (shape4 L).b:=by
      have:=Nat.mul_le_mul_left (4*d) hb
      omega
    have h1:ch (shape4 L)=shape4 L:=by simp [ch,max_eq_left hl]
    have h2:ch (shape4 R)=shape4 R:=by simp [ch,max_eq_left hj]
    change dot g.vector (shape4 R) = _ at hz
    rw [h1,h2,hz] at pay
    have hy':=dot_mono86 (v:=g.vector) (w:=g.vector) ⟨le_rfl,le_rfl,le_rfl⟩ hy
    refine pay.trans ?_
    calc
      _ = d*(12*v*dot g.vector (shape4 f))+(3*v+9*u)*dot g.vector (shape4 L):=by ring
      _ ≤ d*(12*v*dot g.vector y)+dot (coeffA (pull88 u v) (3*v+9*u) g.vector) (shape4 L):=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hy')) (rawA _ _ _ _)
  right
  have hjr:Jcost g.vector (shape4 R)=
      4*d*Jcost g.vector (shape4 f)+Jcost g.vector (shape4 L):=by
    unfold Jcost
    rw [hs.2.1,hs.2.2]
    ring
  have hy':Jcost g.vector (shape4 f) ≤ dot g.vector (ch y):=by
    rw [←Jdot _ hb]
    exact dot_mono86 ⟨le_rfl,le_rfl,le_rfl⟩ ⟨max_le_max hy.1 hy.2.1,hy.2.1,hy.2.2⟩
  rw [Jdot _ (le_of_not_ge hj),hjr] at pay
  refine pay.trans ?_
  calc
    _ = d*(12*v*Jcost g.vector (shape4 f))+
        (3*v*Jcost g.vector (shape4 L)+9*u*dot g.vector (ch (shape4 L))):=by ring
    _ ≤ d*(12*v*dot g.vector (ch y))+
        dot (coeffB (pull88 u v) (3*v+9*u) (3*v) (9*u) g.vector) (shape4 L):=
      Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hy'))
        (crossB _ _ _ _ _ (jbound86 L))

end Retained
end
end Koala6979.Proof07

