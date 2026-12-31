import ProximityPrize.SubmissionLower.EntryRiseLeaf16
import ProximityPrize.SubmissionLower.EntryPairReject
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace Aster71.Swell
set_option backward.isDefEq.respectTransparency false
open Finset Banner Biv Contact Census Koala73.Geometry Koala73.Loom Tests
open scoped Classical
variable{a b c d e f g h i j k l m n p q r s t u v w x y L δ:ℕ}
set_option maxHeartbeats 4100000
set_option maxRecDepth 18000
def Block.duet_passes(b u a w l d c i:ℕ)(x:Block):=
 let m:=x.depth
 let e:=x.scale
 let j:=x.top
 let δ:=x.charge
 decide (d≤e∧(i≤132052*b∨132113*b≤ i)∧max i (132113*b)≤j ∧
  e*(j+178305-132052)+j+131071*(a-b)≤m*178305) &&
  corner b u a w l m e δ c (max i (132052*b)) 981 && corner b u a w l m e δ c (max i (132113*b)) 1042 &&
  corner b u a w l m e δ c j 981 && corner b u a w l m e δ c j 1042 &&
  meterTest b u a w m e δ

theorem duet_coupon{z:Block}(ht:a≤l)(hx:z.duet_passes b u a w l 0 c i=true)
  (hlo:981≤h)(hh:h≤1042)(hl:i≤L)(hr:L≤z.top)
  (hd:(131071+h)*b≤L):
  allowed (131071+h) L z.depth z.scale ∧
  Funding b u L h l a w z.depth z.scale z.charge c:=by
 rcases z with ⟨m,e,j,δ⟩
 simp only[Block.duet_passes,Bool.and_eq_true,decide_eq_true_eq] at hx
 obtain⟨⟨⟨⟨⟨⟨_,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩:=hx
 change L≤j at hr
 have ha:allowed 132052 j m e:=⟨by decide,(Nat.le_add_right ..).trans hk⟩
 have hw:L+131071*(a-b)≤limitAt (131071+h) L m e:=by
  have hv:=Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-132052 by omega)
  unfold limitAt
  omega
 have hV:=hm
 simp only[meterTest,Bool.and_eq_true,decide_eq_true_eq] at hV
 obtain⟨⟨⟨_,_,hA,hR⟩,_⟩,_⟩:=hV
 exact⟨⟨by omega,(Nat.add_le_add (Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-132052 by omega)) hr).trans ha.2⟩,meter_sound hm,hA,hR,ht,hw,
  Good.seed_trapezoid ha hi hj (corner_sound hA hR h₀) (corner_sound hA hR h₁)
   (corner_sound hA hR h₂) (corner_sound hA hR h₃) hlo hh hl hr hd⟩

def duet_ready(b u:ℕ):ℕ→ List Coupon→Bool
 | i,[]=>decide ((b+u)*178305≤ i)
 | i,z::zs=>decide (z.a≤z.l) && z.block.duet_passes b u z.a z.w z.l 0 z.c i &&
   duet_ready b u z.block.top zs

theorem duet_available{zs:List Coupon}(hr:duet_ready (b+c) (u+v) i zs=true)
  (hf:zs.all (mid_fitsOne b u c v x y)=true)(hx:MidAllows b u c v n x)(hy:MidAllows c v b u p y)
  (hlo:981≤h)(hh:h≤1042)(hl:i≤L)(ht:L<(b+c+(u+v))*178305)(hd:(131071+h)*(b+c)≤L):
  MidTwins b u n c v p L h:=by
 induction zs generalizing i with
 | nil=>rw[duet_ready,decide_eq_true_eq] at hr;omega
 | cons z zs ih=>
  simp only[duet_ready,Bool.and_eq_true,decide_eq_true_eq] at hr
  rw[List.all_cons,Bool.and_eq_true] at hf
  by_cases he:L≤z.block.top
  · have⟨ha,hb⟩:=duet_coupon hr.1.1 hr.1.2 hlo hh hl he hd
    obtain⟨hz,_⟩:=hf
    simp only[mid_fitsOne,Bool.and_eq_true,decide_eq_true_eq] at hz
    exact⟨_,_,_,_,_,_,_,_,_,_,_,_,hx,hy,hz.1.1,hz.1.2,ha,cheaper hb hz.2⟩
  exact ih hr.2 hf.2 (by omega)


end Aster71.Swell
end
noncomputable section
namespace Aster71.Contact.MidPair
set_option backward.isDefEq.respectTransparency false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Banner Swell Layers Raw Census MidGrid ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k E:Type} [Field k][Field E][Algebra (Polynomial k) E]
 [IsFractionRing (Polynomial k) E][CharP k 2130706433][CharP E 2130706433][Infinite E]
 {fam:Family}{ρ:K →+* k}{T S:Finset K}{R H G F P:Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
set_option maxHeartbeats 4100000
set_option maxRecDepth 18000
structure JetCertificate(b u n c v p:ℕ):Prop where
 tallH:Quote (117768^2) b u 292 128 n
 tallG:Quote (117768^2) c v 292 128 p
 care:∀L h,981≤h→h≤1042→(131071+h)*(b+c)≤L →
  L<(b+c+(u+v))*178305→MidTwins b u (n-1) c v (p-1) L h

theorem checked{b u n c v p:ℕ}(x y:ℕ)(zs:List Coupon)
  (hr:duet_ready (b+c) (u+v) (132052*(b+c)) zs=true)
  (hf:zs.all (mid_fitsOne b u c v x y)=true)
  (ha:MidAllows b u c v (n-1) x∧MidAllows c v b u (p-1) y ∧
   Quote (117768^2) b u 292 128 n∧Quote (117768^2) c v 292 128 p):
  JetCertificate b u n c v p:=
 ⟨ha.2.2.1,ha.2.2.2,fun _ h hlo hh hL ht=>
  duet_available hr hf ha.1 ha.2.1 hlo hh
   ((Nat.mul_le_mul_right _ (show 132052≤131071+h by omega)).trans hL) ht hL⟩

private theorem fullLift{n:ℕ}(hA:Atom R H)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)
  (hn:n≤T.card)(G:Form k):Rich fam jets (H*G) H (n-1):=by
 have hs:T⊆hits fam jets H:=fun z hz=>mem_filter.mpr ⟨h.inside hz,h.vanishes z hz⟩
 have he:=card_le_card hs
 have hp:=card_pos.mpr h.nonempty
 exact⟨⟨hA.prime,dvd_mul_right H G,hA.positive⟩,
  ⟨⟨h.toTypeCap,filter_subset _ _,h.nonempty.mono hs,fun _ hz=>(mem_filter.mp hz).2⟩,
   h.active,h.small⟩,by omega⟩

theorem reject_jet{n p:ℕ}{D:Polynomial k}{A:Axis k}{R':Form k}
  (τ:JetTrace ρ fam D A)(hlo:981≤D.natDegree)(hhi:D.natDegree≤1042)
  (hA:Atom R H)(gA:Atom R' G)(g:MidConcrete k fam jets)(fit:Fits fam 132125)
  (h:Full fam jets (toE H) H.totalDegree (Raw.index H) T)
  (j:Full fam jets (toE G) G.totalDegree (Raw.index G) S)
  (hH:PolyBox k 1100000000 (toE H))(hG:PolyBox k 1100000000 (toE G))
  (hn:n≤T.card)(hp:p≤S.card)(hc:IsRelPrime (toE H) (toE G))
  (cert:JetCertificate H.totalDegree (Raw.index H) n G.totalDegree (Raw.index G) p):
  False:=by
 by_cases ht:(H.totalDegree+Raw.index H)*178305≤altitude 132125 H
 · exact(not_lt_of_ge (Nat.cast_le.mpr hn:(n:ℚ)≤T.card))
    ((tall_cost hA h g fit ht).trans_lt cert.tallH.basic)
 by_cases htG:(G.totalDegree+Raw.index G)*178305≤altitude 132125 G
 · exact(not_lt_of_ge (Nat.cast_le.mpr hp:(p:ℚ)≤S.card))
    ((tall_cost gA j g fit htG).trans_lt cert.tallG.basic)
 have h₁:=fullLift hA h hn G
 have h₂:=fullLift gA j hp H
 rw[mul_comm G H] at h₂
 apply τ.mid_joint h₁ h₂ hc g hhi
 refine cert.care _ _ hlo hhi ?_ ?_
 · rw[mul_add]
   exact Nat.add_le_add (altitude_degree _ hA.prime.ne_zero) (altitude_degree _ gA.prime.ne_zero)
 · have hd:131071+D.natDegree≤132125:=by omega
   have he:=altitude_mono hd H
   have hf:=altitude_mono hd G
   omega

end Aster71.Contact.MidPair
end
noncomputable section
namespace Aster71.Contact.MidPair.Duet
section
open Swell Biv Tests
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
def newton(n x:ℕ):=(x*x+n+2*x-1)/(2*x)
def sqrtUp(n:ℕ):=
 let x:=2^((n.log2+2)/2)
 newton n (newton n (newton n x))
def top(a b h:ℕ):=(b+sqrtUp (b*b+4*(a+h*h))+3)/2
def ceilEu(a b:ℕ):=(a+b-1)/b
def level(e l t x m n k:ℕ):=
 let r:=1042*k
 let i:=ceilEu (1042^2*(m+n)) x
 let j:=ceilEu (1042*n) x
 let p:=i+ceilEu (39*1042*m*47234) (38*x)
 let q:=j+ceilEu (39*1042*m*t) (38*e*x)
 min (1042*l) (max (top p j r) (top i q r))
def layers(f:ℕ→ℕ)(u w N:ℕ):ℕ→ List (ℕ×ℕ)
 | 0=>[]
 | r+1=>
  let k:=u*w*(N-r-1)/(6*N)
  (k,f k)::layers f u w N r
def tickets(b u a w l e x N:ℕ):Tiers:=
 let f:=level e l (hazard u) x (midBoth b u a w l) (midDrift b u l)
 let z:=f (u*w/6)
 let t:=layers f u w N (N-1)
 ⟨(massFast a w-massFast (a-b) (w-u))*z-Tiers.rebate a w b u z u t,z,t⟩

structure Bid where
 a:ℕ
 w:ℕ
 l:ℕ
 c:ℕ
 m:ℕ
 e:ℕ
 j:ℕ
 d:ℕ
 slot:ℕ

def splitLevel (z:ℕ)(r:Bid) : ℕ × ℕ :=
 let n:=Nat.mod z 32
 let v:=Nat.shiftRight z (Nat.add 5 (Nat.mul 4 r.slot))
 let sel (i:ℕ):=match Nat.mod i 4 with | 0 => n | a => a
 (sel v,sel (Nat.shiftRight v 2))

def make(b u c v x y N:ℕ)(r:Bid):Coupon:=
 ⟨r.a,r.w,r.l,r.c,⟨r.m,r.e,r.j,r.d⟩,
  tickets b u r.a r.w r.l r.e x (splitLevel N r).1,tickets c v r.a r.w r.l r.e y (splitLevel N r).2⟩

def cash(b u c v n:ℕ):=
 (720*(n-1)-midFee b u b u-midFee b u c v)/720000000-4

theorem attest{b u n c v p:ℕ}(N:ℕ)(rs:List Bid)
  (hr:let x:=cash b u c v n
     let y:=cash c v b u p
     let zs:=rs.map (make b u c v x y N)
     duet_ready (b+c) (u+v) (132052*(b+c)) zs=true ∧
     zs.all (mid_fitsOne b u c v x y)=true ∧
     MidAllows b u c v (n-1) x∧MidAllows c v b u (p-1) y ∧
     MidGrid.Quote (117768^2) b u 292 128 n∧MidGrid.Quote (117768^2) c v 292 128 p):
  JetCertificate b u n c v p:=
 checked _ _ _ hr.1 hr.2.1 hr.2.2

end
section
open Swell Biv
set_option maxHeartbeats 4600000
set_option maxRecDepth 28000
def chart (b u : ℕ) : ℕ → List Bid → Bool
  | i, [] => decide ((b+u)*178305 ≤ i)
  | i, r::rs =>
    let blk : Block := ⟨r.m,r.e,r.j,r.d⟩
    decide (r.a≤r.l) && blk.duet_passes b u r.a r.w r.l 0 r.c i && chart b u r.j rs

theorem reuse (b u c v x y N i : ℕ) (rs : List Bid) :
    duet_ready (b+c) (u+v) i (rs.map (make b u c v x y N)) =
      chart (b+c) (u+v) i rs := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih => rw [List.map_cons,duet_ready,ih];rfl

def expand (n : ℕ) := (n / 128) <<< (n%128)
def parse (n : ℕ) : Bid :=
  ⟨n%4194304,(n>>>22)%4194304,(n>>>44)%4194304,expand ((n>>>66)%268435456),
    (n>>>94)%16777216,(n>>>118)%262144,(n>>>136)%33554432,expand ((n>>>161)%268435456),0⟩
def unpack : ℕ → ℕ → List Bid
  | 0,_ => []
  | t+1,n => {parse n with slot:=t} :: unpack t (n>>>189)
def Route (B U k z : ℕ) := chart B U (132052*B) (unpack k z) = true
abbrev Proof (b u n c v p : ℕ) := JetCertificate b u (n*1000000000000) c v (p*1000000000000)

theorem certify {b u n c v p k z : ℕ} (N : ℕ)
    (hr : Route (b+c) (u+v) k z)
    (hf : let x := cash b u c v (n*1000000000000)
          let y := cash c v b u (p*1000000000000)
          let zs := (unpack k z).map (make b u c v x y N)
          zs.all (mid_fitsOne b u c v x y) = true ∧
          MidAllows b u c v (n*1000000000000-1) x ∧ MidAllows c v b u (p*1000000000000-1) y ∧
          MidGrid.Quote (117768^2) b u 292 128 (n*1000000000000) ∧
          MidGrid.Quote (117768^2) c v 292 128 (p*1000000000000)) : Proof b u n c v p :=
  attest N (unpack k z) ⟨(reuse ..).trans hr,hf⟩

-- Each pair has the same totals B = b+c, U = u+v throughout this table.
-- The initial six bits give the number of bids. Each row has b (5), u (4), n (18), p (18), N (5), and two 2-bit selectors for each bid.
-- The costs are in the same units as Proof.
def rateWord (data i : ℕ) : ℕ := data >>> (6+(50+4*(data%64))*i)

def rateTest (B U k z d : ℕ) : Bool :=
  let b := d%32
  let u := (d>>>5)%16
  let n := (d>>>9)%262144
  let p := (d>>>27)%262144
  let N := (d>>>45)
  let c := B-b
  let v := U-u
  decide (b≤B ∧ u≤U ∧
          let x := cash b u c v (n*1000000000000)
          let y := cash c v b u (p*1000000000000)
          let zs := (unpack k z).map (make b u c v x y N)
          zs.all (mid_fitsOne b u c v x y) = true ∧
          MidAllows b u c v (n*1000000000000-1) x ∧ MidAllows c v b u (p*1000000000000-1) y ∧
          MidGrid.Quote (117768^2) b u 292 128 (n*1000000000000) ∧
          MidGrid.Quote (117768^2) c v 292 128 (p*1000000000000))
abbrev pairPrice (B U d : ℕ) :=
  Proof (d%32) ((d>>>5)%16) ((d>>>9)%262144)
    (B-d%32) (U-(d>>>5)%16) ((d>>>27)%262144)

namespace FastDuet
open Tests
local infixl:65 " +ₕ " => Nat.add
local infixl:65 " -ₕ " => Nat.sub
local infixl:70 " *ₕ " => Nat.mul
local infixl:70 " /ₕ " => Nat.div
local infixl:70 " %ₕ " => Nat.mod
local infixr:80 " ^ₕ " => Nat.pow

def atomN {A : Sort _} (x:ℕ) (f:ℕ→A) : A := Nat.casesOn (Nat.add x 1) (f 0) f

theorem atomNEq {A:Sort _} (x:ℕ) (f:ℕ→A): atomN x f=f x:=rfl
def tierMoments(q r:ℕ):ℕ×ℕ:=
 atomN q fun q => atomN r fun r => 
 let a:=(q +ₕ 5) *ₕ (q +ₕ 6) *ₕ (q +ₕ 7) /ₕ 6
 let b:=(q +ₕ 4) *ₕ (q +ₕ 5) *ₕ (q +ₕ 6) /ₕ 6
 let c:=(q +ₕ 3) *ₕ (q +ₕ 4) *ₕ (q +ₕ 5) /ₕ 6
 let d:=(q +ₕ 5) *ₕ (q +ₕ 6) *ₕ (q +ₕ 7) *ₕ (q +ₕ 8) /ₕ 24
 let e:=(q +ₕ 4) *ₕ (q +ₕ 5) *ₕ (q +ₕ 6) *ₕ (q +ₕ 7) /ₕ 24
 let f:=(q +ₕ 3) *ₕ (q +ₕ 4) *ₕ (q +ₕ 5) *ₕ (q +ₕ 6) /ₕ 24
 let g:=(q +ₕ 2) *ₕ (q +ₕ 3) *ₕ (q +ₕ 4) *ₕ (q +ₕ 5) /ₕ 24
 match r with
 | 0=>(a *ₕ 1 +ₕ (b *ₕ 19 +ₕ c *ₕ 16),d *ₕ 0 +ₕ (e *ₕ 65 +ₕ (f *ₕ 245 +ₕ g *ₕ 86)))
 | 1=>(a *ₕ 2 +ₕ (b *ₕ 23 +ₕ c *ₕ 11),d *ₕ 1 +ₕ (e *ₕ 97 +ₕ (f *ₕ 244 +ₕ g *ₕ 54)))
 | 2=>(a *ₕ 4 +ₕ (b *ₕ 25 +ₕ c *ₕ 7),d *ₕ 4 +ₕ (e *ₕ 134 +ₕ (f *ₕ 227 +ₕ g *ₕ 31)))
 | 3=>(a *ₕ 7 +ₕ (b *ₕ 25 +ₕ c *ₕ 4),d *ₕ 10 +ₕ (e *ₕ 173 +ₕ (f *ₕ 197 +ₕ g *ₕ 16)))
 | 4=>(a *ₕ 11 +ₕ (b *ₕ 23 +ₕ c *ₕ 2),d *ₕ 21 +ₕ (e *ₕ 208 +ₕ (f *ₕ 160 +ₕ g *ₕ 7)))
 | _=>(a *ₕ 16 +ₕ (b *ₕ 19 +ₕ c *ₕ 1),d *ₕ 38 +ₕ (e *ₕ 236 +ₕ (f *ₕ 119 +ₕ g *ₕ 3)))


def momentsSmall(w:ℕ):ℕ×ℕ:=
 atomN w fun w => 
 if 4≤w /ₕ 6 then tierMoments (w /ₕ 6 -ₕ 4) (w %ₕ 6) else (momentN 0 w,momentN 1 w)


theorem momentsSmall_eq(w:ℕ):
  momentsSmall w=(momentN 0 w,momentN 1 w):=by
 change (if 4≤w/6 then tierMoments (w/6-4) (w%6) else (momentN 0 w,momentN 1 w))=_
 split
 · next hn=>
    obtain⟨q,hq⟩:=Nat.exists_eq_add_of_le' hn
    have hr:=Nat.mod_lt w (by decide:0<6)
    unfold momentN
    rw[hq,Nat.add_sub_cancel]
    generalize w%6=r at *
    interval_cases r<;>rfl
 · rfl

def piece (v r:ℕ):=Nat.mod (Nat.shiftRight v (Nat.mul 10 r)) 1024

def low0 (j r:ℕ):= ((24 *ₕ j +ₕ 252) *ₕ j +ₕ 792) *ₕ j +ₕ piece 0x8d300bd2a0a5360 r
def low1 (j r:ℕ):= (((11 *ₕ j +ₕ 118) *ₕ j +ₕ 384) *ₕ j +ₕ piece 0x4e9905e970569b0 r) *ₕ j +ₕ piece 0x1003b0005b0801b r
private theorem div3m (q:ℕ):6*((q+1)*(q+2)*(q+3)/6)=(q+1)*(q+2)*(q+3):=by
 apply Nat.mul_div_cancel'
 convert Nat.factorial_dvd_ascFactorial (q+1) 3 using 1
 <;> norm_num [Nat.ascFactorial,Nat.factorial]
 <;> ring
private theorem div4m (q:ℕ):24*((q+1)*(q+2)*(q+3)*(q+4)/24)=(q+1)*(q+2)*(q+3)*(q+4):=by
 apply Nat.mul_div_cancel'
 convert Nat.factorial_dvd_ascFactorial (q+1) 4 using 1
 <;> norm_num [Nat.ascFactorial,Nat.factorial]
 <;> ring
private theorem series0 (q x y z:ℕ):
  864*((q+5)*(q+6)*(q+7)/6*x+((q+4)*(q+5)*(q+6)/6*y+(q+3)*(q+4)*(q+5)/6*z))=
  144*((q+5)*(q+6)*(q+7)*x+((q+4)*(q+5)*(q+6)*y+(q+3)*(q+4)*(q+5)*z)):=by
 let a:=(q+5)*(q+6)*(q+7)/6
 let b:=(q+4)*(q+5)*(q+6)/6
 let c:=(q+3)*(q+4)*(q+5)/6
 calc
  _=144*(6*a*x+(6*b*y+6*c*z)):=by dsimp [a,b,c]; ring
  _=_:=by rw[show 6*a=_ from div3m (q+4),show 6*b=_ from div3m (q+3),show 6*c=_ from div3m (q+2)] <;> rfl
private theorem series1 (q x y z w:ℕ):
  864*((q+5)*(q+6)*(q+7)*(q+8)/24*x+((q+4)*(q+5)*(q+6)*(q+7)/24*y+((q+3)*(q+4)*(q+5)*(q+6)/24*z+(q+2)*(q+3)*(q+4)*(q+5)/24*w)))=
  36*((q+5)*(q+6)*(q+7)*(q+8)*x+((q+4)*(q+5)*(q+6)*(q+7)*y+((q+3)*(q+4)*(q+5)*(q+6)*z+(q+2)*(q+3)*(q+4)*(q+5)*w))):=by
 let a:=(q+5)*(q+6)*(q+7)*(q+8)/24
 let b:=(q+4)*(q+5)*(q+6)*(q+7)/24
 let c:=(q+3)*(q+4)*(q+5)*(q+6)/24
 let d:=(q+2)*(q+3)*(q+4)*(q+5)/24
 calc
  _=36*(24*a*x+(24*b*y+(24*c*z+24*d*w))):=by dsimp [a,b,c,d]; ring
  _=_:=by rw[show 24*a=_ from div4m (q+4),show 24*b=_ from div4m (q+3),show 24*c=_ from div4m (q+2),show 24*d=_ from div4m (q+1)] <;> rfl

private theorem low_eq (q r:ℕ)(hr:r<6):
  let w:=(q+4)*6+r
  864*(tierMoments q r).1=low0 w r ∧
  864*(tierMoments q r).2+27=low1 w r:=by
 dsimp only
 interval_cases r
 · change 864*_ = ((24*((q+4)*6+0)+252)*((q+4)*6+0)+792)*((q+4)*6+0)+864 ∧
     864*_+27=(((11*((q+4)*6+0)+118)*((q+4)*6+0)+384)*((q+4)*6+0)+432)*((q+4)*6+0)+27
   constructor
   · exact (series0 q 1 19 16).trans (by ring)
   · exact (congrArg (fun a=>a+27) (series1 q 0 65 245 86)).trans (by ring)
 · change 864*_ = ((24*((q+4)*6+1)+252)*((q+4)*6+1)+792)*((q+4)*6+1)+660 ∧
     864*_+27=(((11*((q+4)*6+1)+118)*((q+4)*6+1)+384)*((q+4)*6+1)+346)*((q+4)*6+1)+32
   constructor
   · exact (series0 q 2 23 11).trans (by ring)
   · exact (congrArg (fun a=>a+27) (series1 q 1 97 244 54)).trans (by ring)
 · change 864*_ = ((24*((q+4)*6+2)+252)*((q+4)*6+2)+792)*((q+4)*6+2)+672 ∧
     864*_+27=(((11*((q+4)*6+2)+118)*((q+4)*6+2)+384)*((q+4)*6+2)+368)*((q+4)*6+2)+91
   constructor
   · exact (series0 q 4 25 7).trans (by ring)
   · exact (congrArg (fun a=>a+27) (series1 q 4 134 227 31)).trans (by ring)
 · change 864*_ = ((24*((q+4)*6+3)+252)*((q+4)*6+3)+792)*((q+4)*6+3)+756 ∧
     864*_+27=(((11*((q+4)*6+3)+118)*((q+4)*6+3)+384)*((q+4)*6+3)+378)*((q+4)*6+3)+0
   constructor
   · exact (series0 q 7 25 4).trans (by ring)
   · exact (congrArg (fun a=>a+27) (series1 q 10 173 197 16)).trans (by ring)
 · change 864*_ = ((24*((q+4)*6+4)+252)*((q+4)*6+4)+792)*((q+4)*6+4)+768 ∧
     864*_+27=(((11*((q+4)*6+4)+118)*((q+4)*6+4)+384)*((q+4)*6+4)+400)*((q+4)*6+4)+59
   constructor
   · exact (series0 q 11 23 2).trans (by ring)
   · exact (congrArg (fun a=>a+27) (series1 q 21 208 160 7)).trans (by ring)
 · change 864*_ = ((24*((q+4)*6+5)+252)*((q+4)*6+5)+792)*((q+4)*6+5)+564 ∧
     864*_+27=(((11*((q+4)*6+5)+118)*((q+4)*6+5)+384)*((q+4)*6+5)+314)*((q+4)*6+5)+64
   constructor
   · exact (series0 q 16 19 1).trans (by ring)
   · exact (congrArg (fun a=>a+27) (series1 q 38 236 119 3)).trans (by ring)
def exactMoments(w:ℕ):ℕ×ℕ:=
 atomN w fun w =>
 if 4≤w/6 then
  atomN (w %ₕ 6) fun r =>
  (low0 w r /ₕ 864,(low1 w r -ₕ 27) /ₕ 864)
 else (momentN 0 w,momentN 1 w)

theorem exactMoments_eq (w:ℕ):exactMoments w=(momentN 0 w,momentN 1 w):=by
 rw[←momentsSmall_eq]
 simp only[exactMoments,momentsSmall,atomNEq]
 change (if 4≤w/6 then (low0 w (w%6)/864,(low1 w (w%6)-27)/864) else _)=(if 4≤w/6 then tierMoments (w/6-4) (w%6) else _)
 split
 · next h=>
    have hh:=low_eq (w/6-4) (w%6) (Nat.mod_lt _ (by decide))
    dsimp only at hh
    rw[Nat.sub_add_cancel h,show w/6*6+w%6=w by omega] at hh
    rw[←hh.1,←hh.2,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0<864),
       Nat.mul_div_cancel_left _ (by decide : 0<864)]
 · rfl

def boxMass(a w:ℕ):=
 atomN a fun a => atomN w fun w => let t:=exactMoments w; (a +ₕ 1) *ₕ t.1 -ₕ t.2

theorem boxMass_eq(a w:ℕ):boxMass a w=massFast a w:=by
 simp only[atomNEq,boxMass,exactMoments_eq,massFast] <;> rfl

def prefixSmall(a w j:ℕ):=
 atomN a fun a => atomN w fun w => atomN j fun j => 
 let d:=w -ₕ j
 (2 *ₕ boxMass (a -ₕ d) j +ₕ d *ₕ (boxMass a j +ₕ boxMass (a -ₕ d +ₕ 1) j)
   -ₕ d *ₕ (boxMass (a -ₕ 1) (j -ₕ 1) +ₕ boxMass (a -ₕ d) (j -ₕ 1))) /ₕ 2


theorem prefixSmall_eq(a w j:ℕ):prefixSmall a w j=prefixMass a w j:=by
 simp only[atomNEq,prefixSmall,boxMass_eq,prefixMass] <;> rfl

def diff0 (j r:ℕ):= (72 *ₕ j +ₕ 432) *ₕ j +ₕ piece 0x5a240a22405a360 r
def diff1 (j r:ℕ):= ((44 *ₕ j +ₕ 288) *ₕ j +ₕ piece 0x5d1e0751e05d240 r) *ₕ j +ₕ piece 0x200a00008028000 r

private theorem lowDiff (w:ℕ) (hw:1≤w) :
 low0 (w-1) ((w-1)%6)+diff0 w (w%6)=low0 w (w%6) ∧
 low1 (w-1) ((w-1)%6)+diff1 w (w%6)=low1 w (w%6):=by
 obtain⟨j,rfl⟩:=Nat.exists_eq_add_of_le' hw
 rw[Nat.add_sub_cancel]
 have hr:=Nat.mod_lt j (by decide:0<6)
 have hm:(j+1)%6=(j%6+1)%6:=by omega
 rw[hm]
 generalize j%6=r at *
 interval_cases r
 · change (((24*(j)+252)*(j)+792)*(j)+864)+((72*(j+1)+432)*(j+1)+360)=(((24*(j+1)+252)*(j+1)+792)*(j+1)+660) ∧ ((((11*(j)+118)*(j)+384)*(j)+432)*(j)+27)+(((44*(j+1)+288)*(j+1)+372)*(j+1)+160)=((((11*(j+1)+118)*(j+1)+384)*(j+1)+346)*(j+1)+32)
   constructor <;> ring
 · change (((24*(j)+252)*(j)+792)*(j)+660)+((72*(j+1)+432)*(j+1)+576)=(((24*(j+1)+252)*(j+1)+792)*(j+1)+672) ∧ ((((11*(j)+118)*(j)+384)*(j)+346)*(j)+32)+(((44*(j+1)+288)*(j+1)+480)*(j+1)+128)=((((11*(j+1)+118)*(j+1)+384)*(j+1)+368)*(j+1)+91)
   constructor <;> ring
 · change (((24*(j)+252)*(j)+792)*(j)+672)+((72*(j+1)+432)*(j+1)+648)=(((24*(j+1)+252)*(j+1)+792)*(j+1)+756) ∧ ((((11*(j)+118)*(j)+384)*(j)+368)*(j)+91)+(((44*(j+1)+288)*(j+1)+468)*(j+1)+0)=((((11*(j+1)+118)*(j+1)+384)*(j+1)+378)*(j+1)+0)
   constructor <;> ring
 · change (((24*(j)+252)*(j)+792)*(j)+756)+((72*(j+1)+432)*(j+1)+576)=(((24*(j+1)+252)*(j+1)+792)*(j+1)+768) ∧ ((((11*(j)+118)*(j)+384)*(j)+378)*(j)+0)+(((44*(j+1)+288)*(j+1)+480)*(j+1)+160)=((((11*(j+1)+118)*(j+1)+384)*(j+1)+400)*(j+1)+59)
   constructor <;> ring
 · change (((24*(j)+252)*(j)+792)*(j)+768)+((72*(j+1)+432)*(j+1)+360)=(((24*(j+1)+252)*(j+1)+792)*(j+1)+564) ∧ ((((11*(j)+118)*(j)+384)*(j)+400)*(j)+59)+(((44*(j+1)+288)*(j+1)+372)*(j+1)+128)=((((11*(j+1)+118)*(j+1)+384)*(j+1)+314)*(j+1)+64)
   constructor <;> ring
 · change (((24*(j)+252)*(j)+792)*(j)+564)+((72*(j+1)+432)*(j+1)+864)=(((24*(j+1)+252)*(j+1)+792)*(j+1)+864) ∧ ((((11*(j)+118)*(j)+384)*(j)+314)*(j)+64)+(((44*(j+1)+288)*(j+1)+576)*(j+1)+0)=((((11*(j+1)+118)*(j+1)+384)*(j+1)+432)*(j+1)+27)
   constructor <;> ring

private theorem scl (w:ℕ) (hw:24≤w):
  864*momentN 0 w=low0 w (w%6) ∧
  864*momentN 1 w+27=low1 w (w%6):=by
 have hh:=low_eq (w/6-4) (w%6) (Nat.mod_lt _ (by decide))
 dsimp only at hh
 have hq:4≤w/6:=by omega
 rw[Nat.sub_add_cancel hq,show w/6*6+w%6=w by omega] at hh
 have hx:=(momentsSmall_eq w).symm
 change (momentN 0 w,momentN 1 w)=(if 4≤w/6 then tierMoments (w/6-4) (w%6) else _) at hx
 rw[if_pos hq] at hx
 rw[←hx] at hh
 exact hh

private theorem lowDom (j:ℕ) (hj:24≤j):
  momentN 1 j≤j*momentN 0 j:=by
 obtain⟨h0,h1⟩:=scl j hj
 have hr:=Nat.mod_lt j (by decide:0<6)
 generalize j%6=r at *
 have hk:564≤piece 0x8d300bd2a0a5360 r ∧ piece 0x4e9905e970569b0 r≤432 ∧ piece 0x1003b0005b0801b r≤91:=by
  interval_cases r <;> decide +kernel
 have h:low1 j r≤j*low0 j r+27:=by
  obtain⟨hh,hb,hc⟩:=hk
  change (((11*j+118)*j+384)*j+piece 0x4e9905e970569b0 r)*j+piece 0x1003b0005b0801b r≤j*(((24*j+252)*j+792)*j+piece 0x8d300bd2a0a5360 r)+27
  calc
   _≤(((11*j+118)*j+384)*j+432)*j+91:=by gcongr
   _≤j*(((24*j+252)*j+792)*j+564)+27:=by
    obtain⟨x,rfl⟩:=Nat.exists_eq_add_of_le' hj
    ring_nf
    gcongr <;> norm_num
   _≤_:=by gcongr
 rw[←h1,←h0,mul_left_comm] at h
 omega

private theorem balance (a d x y u v D E:ℕ) (ha:d≤a) (hp:1≤a)
 (hx:y≤(a-d+1)*x) (hu:v≤(a-d+1)*u) (hv:v≤a*u)
 (hD:864*u+D=864*x) (hE:864*v+E=864*y):
  2*(a+1)*(864*x)+d*(2*a+1-d)*D - 2*(864*y+d*E) =
  864*(2*((a-d+1)*x-y)+d*(((a+1)*x-y)+((a-d+1+1)*x-y))-
    d*(((a-1+1)*u-v)+((a-d+1)*u-v))):=by
 rw[Nat.mul_sub 864, Nat.sub_add_cancel hp]
 have h1:y≤(a+1)*x:=by apply hx.trans;gcongr;omega
 have h2:y≤(a-d+1+1)*x:=by apply hx.trans;gcongr;omega
 have ht:d≤2*a+1:=by omega
 have hq:2*(a+1)*(864*x)+d*(2*a+1-d)*D+864*(d*((a*u-v)+((a-d+1)*u-v))) =
   2*(864*y+d*E)+864*(2*((a-d+1)*x-y)+d*(((a+1)*x-y)+((a-d+1+1)*x-y))):=by
  have hD' : (D:ℤ)=864*x-864*u:=by omega
  have hE' : (E:ℤ)=864*y-864*v:=by omega
  zify [ht,ha,hx,hu,hv,h1,h2]
  rw [hD',hE']
  ring
 omega

def guardP (j w a y n:ℕ):ℕ:=
 cond (Nat.ble 25 j && Nat.ble j w && Nat.ble w a) y n
theorem guardP_eq(j w a y n:ℕ):guardP j w a y n=(if 25≤j ∧ j≤w ∧ w≤a then y else n):=by
 unfold guardP
 generalize h:(Nat.ble 25 j && Nat.ble j w && Nat.ble w a) = b
 have hc:b=true ↔ 25≤j ∧ j≤w ∧ w≤a:=by
  rw [←h]
  simp only[Bool.and_eq_true,Nat.ble_eq,and_assoc]
 simp only [←hc]
 cases b <;> rfl

def coreP(a w j:ℕ):ℕ :=
 atomN j fun j =>
 guardP j w a (
  let d:=w -ₕ j
  let r:=j %ₕ 6
  (2 *ₕ (a +ₕ 1) *ₕ low0 j r +ₕ d *ₕ (2 *ₕ a +ₕ 1 -ₕ d) *ₕ diff0 j r
    -ₕ 2 *ₕ ((low1 j r -ₕ 27) +ₕ d *ₕ diff1 j r)) /ₕ 1728) (prefixSmall a w j)

theorem coreP_eq (a w j:ℕ):coreP a w j=prefixMass a w j:=by
 simp only [coreP,atomNEq,guardP_eq]
 split
 · next h=>
    obtain⟨hj,hw,ha⟩:=h
    let d:=w-j
    have hd:d≤a:=by unfold d;omega
    have hp:j≤a-d+1:=by unfold d;omega
    obtain⟨h0,h1⟩:=scl j (by omega)
    obtain⟨h2,h3⟩:=scl (j-1) (by omega)
    obtain⟨hD,hE⟩:=lowDiff j (by omega)
    rw[←h0,←h2] at hD
    rw[←h1,←h3] at hE
    have hh:=balance a d (momentN 0 j) (momentN 1 j) (momentN 0 (j-1)) (momentN 1 (j-1))
      (diff0 j (j%6)) (diff1 j (j%6)) hd (by omega)
      ((lowDom j (by omega)).trans (Nat.mul_le_mul_right _ hp))
      ((lowDom (j-1) (by omega)).trans (Nat.mul_le_mul_right _ (by omega)))
      ((lowDom (j-1) (by omega)).trans (Nat.mul_le_mul_right _ (by omega))) hD (by omega)
    change (2*(a+1)*low0 j (j%6)+d*(2*a+1-d)*diff0 j (j%6) -
     2*((low1 j (j%6)-27)+d*diff1 j (j%6)))/1728 = _
    rw [←h0,←h1,Nat.add_sub_cancel,hh,show 1728=864*2 by decide,Nat.mul_div_mul_left _ _ (by decide:0<864)]
    rfl
 · exact prefixSmall_eq _ _ _

def rebateSmall(a w b u z q:ℕ):List (ℕ×ℕ)→ℕ
 | []=>0
 | p::ps=>
  atomN (Tiers.stop w u q p.1) fun s =>
  (if q<s then (coreP a w s -ₕ coreP (a -ₕ b) (w -ₕ u) (s -ₕ q)) *ₕ (Tiers.first z ps -ₕ p.2)
   else 0) +ₕ rebateSmall a w b u z q ps


theorem rebateSmall_eq(a w b u z q:ℕ)(xs:List (ℕ×ℕ)):
  rebateSmall a w b u z q xs=Tiers.rebate a w b u z q xs:=by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>simp only[atomNEq,rebateSmall,Tiers.rebate,coreP_eq,ih] <;> rfl

def fastMin (x y:ℕ) := match Nat.ble x y with | true => x | false => y
def fastMax (x y:ℕ) := match Nat.ble x y with | true => y | false => x
theorem fastMin_eq (x y:ℕ):fastMin x y=min x y:=by
 unfold fastMin
 by_cases h:x≤y
 · rw [Nat.ble_eq.mpr h,min_eq_left h] <;> rfl
 · have hb:Nat.ble x y=false:=by simpa [Bool.eq_false_iff,Nat.ble_eq] using h
   rw[hb,min_eq_right (Nat.le_of_not_ge h)] <;> rfl
theorem fastMax_eq (x y:ℕ):fastMax x y=max x y:=by
 unfold fastMax
 by_cases h:x≤y
 · rw [Nat.ble_eq.mpr h,max_eq_right h] <;> rfl
 · have hb:Nat.ble x y=false:=by simpa [Bool.eq_false_iff,Nat.ble_eq] using h
   rw[hb,max_eq_left (Nat.le_of_not_ge h)] <;> rfl
def aNewton(n x:ℕ):=
 atomN x fun x => (x *ₕ x +ₕ n +ₕ 2 *ₕ x -ₕ 1) /ₕ (2 *ₕ x)
def aSqrt(n:ℕ):=
 atomN n fun n => 
 let x:=2 ^ₕ ((n.log2 +ₕ 2) /ₕ 2)
 aNewton n (aNewton n (aNewton n x))
def aTop(a b h:ℕ):=
 atomN a fun a => atomN b fun b => atomN h fun h => (b +ₕ aSqrt (b *ₕ b +ₕ 4 *ₕ (a +ₕ h *ₕ h)) +ₕ 3) /ₕ 2
def aCeil(a b:ℕ):=(a +ₕ b -ₕ 1) /ₕ b
def aLevel(e l t x m n k:ℕ):=
 atomN m fun m => atomN n fun n => atomN k fun k => 
 let r:=1042 *ₕ k
 let i:=aCeil (1042 ^ₕ 2 *ₕ (m +ₕ n)) x
 let j:=aCeil (1042 *ₕ n) x
 let p:=i +ₕ aCeil (39 *ₕ 1042 *ₕ m *ₕ 47234) (38 *ₕ x)
 let q:=j +ₕ aCeil (39 *ₕ 1042 *ₕ m *ₕ t) (38 *ₕ e *ₕ x)
 fastMin (1042 *ₕ l) (fastMax (aTop p j r) (aTop i q r))

theorem aLevel_eq (e l t x m n:ℕ): aLevel e l t x m n=level e l t x m n:=by
 funext k
 simp only[atomNEq,fastMin_eq,fastMax_eq,aLevel,level]
 <;> rfl

def fastCut(c m n t x y z r:ℕ):=
 Nat.ble (Nat.add (Nat.add (Nat.mul (Nat.mul 1042 (Nat.add m (Nat.mul n x))) (Nat.mul y z)) (Nat.mul t (Nat.mul x r))) 1) (Nat.mul (Nat.mul c (Nat.mul x r)) (Nat.mul y z))

theorem fastCut_eq (c m n t x y z r:ℕ):
 fastCut c m n t x y z r=SquareAffine.cutTest c m n t x y z r:=by
 apply Bool.eq_iff_iff.mpr
 rw[fastCut,SquareAffine.cutTest,decide_eq_true_eq,Nat.ble_eq]
 rfl

def rawNode(u l e p k y m n:ℕ):=
 atomN m fun m => atomN n fun n => atomN p fun p => atomN k fun k => atomN y fun y =>
 (Nat.ble 1 k && Nat.ble (1042 *ₕ k +ₕ 1) y && Nat.ble y (1042 *ₕ l)) &&
  fastCut p (1042 *ₕ (m +ₕ n)) n (39 *ₕ 1042 *ₕ m *ₕ 47234) y (y -ₕ 1042 *ₕ k) (38 *ₕ y +ₕ 40 *ₕ 1042 *ₕ k) y &&
  fastCut p (1042 *ₕ (m +ₕ n)) n (39 *ₕ 1042 *ₕ (m *ₕ hazard u) *ₕ y) y (y -ₕ 1042 *ₕ k) ((38 *ₕ y +ₕ 40 *ₕ 1042 *ₕ k) *ₕ e) y

theorem rawNode_eq (u l e p k y m n:ℕ): rawNode u l e p k y m n =
 (decide (0<k∧1042*k<y∧y≤1042*l) &&
  SquareAffine.cutTest p (1042*(m+n)) n (39*1042*m*47234) y (y-1042*k) (38*y+40*1042*k) y &&
  SquareAffine.cutTest p (1042*(m+n)) n (39*1042*(m*hazard u)*y) y (y-1042*k) ((38*y+40*1042*k)*e) y):=by
 apply Bool.eq_iff_iff.mpr
 simp only[atomNEq,rawNode,fastCut_eq,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq,and_assoc]
 <;> rfl

def fastNode(b u a w l e p k y:ℕ):=rawNode u l e p k y (midBoth b u a w l) (midDrift b u l)

theorem fastNode_eq (b u a w l e p k y:ℕ):fastNode b u a w l e p k y=midNodeTest b u a w l e p k y:=
 rawNode_eq u l e p k y (midBoth b u a w l) (midDrift b u l)

def quickBounds (b u a w l e i j : ℕ) :=
 Nat.ble 3 u && Nat.ble u 14 && Nat.ble 1 e && Nat.ble 4 i &&
 Nat.ble i j && Nat.ble (j +ₕ u) w && Nat.ble w a &&
 Nat.ble (w -ₕ u) (a -ₕ b) && Nat.ble (b *ₕ a +ₕ 1) 2130706433 && Nat.ble (l +ₕ 1) 4000000

def quickTier(h:Tiers)(b u a w l e p i j:ℕ):=
 atomN h.z fun z =>
 atomN h.cap fun cap =>
 atomN ((boxMass a w -ₕ boxMass (a -ₕ b) (w -ₕ u)) *ₕ z) fun vol =>
 quickBounds b u a w l e i j &&
 Tiers.valid z h.levels &&
 Tests.check (fun q => Nat.ble vol
   (cap +ₕ rebateSmall a w b u z (q +ₕ 3) h.levels)) (u -ₕ 2) &&
 fastNode b u a w l e p (u *ₕ w /ₕ 6) z &&
 h.levels.all (fun t => fastNode b u a w l e p t.1 t.2)

theorem ble_decide (x y:ℕ):Nat.ble x y=decide (x ≤ y):=by
 apply Bool.eq_iff_iff.mpr
 rw[Nat.ble_eq,decide_eq_true_eq]

theorem quickTier_eq(h:Tiers)(b u a w l e p i j:ℕ):
  quickTier h b u a w l e p i j=h.mid_test b u a w l e p i j:=by
 apply Bool.eq_iff_iff.mpr
 simp only[atomNEq,quickTier,quickBounds,Tiers.mid_test,fastNode_eq,boxMass_eq,rebateSmall_eq,
  MidAdmitted,ble_decide,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
 <;> rfl

def quickFits(b u c v x y:ℕ)(z:Coupon):=
 atomN z.a fun a=>atomN z.w fun w=>atomN z.l fun l=>atomN z.block.scale fun e=>atomN x fun x=>atomN y fun y=>
 let i:=w /ₕ 3
 let j:=2 *ₕ z.w /ₕ 3
 quickTier z.fst b u a w l e x i j &&
  quickTier z.snd c v a w l e y i j &&
  decide (z.fst.cost z.a z.w b u i j +ₕ z.snd.cost z.a z.w c v i j≤z.c)

def payout(b u a w N:ℕ)(f:ℕ→ℕ):Tiers:=
 let z:=f (u *ₕ w /ₕ 6)
 let t:=layers f u w N (N -ₕ 1)
 ⟨(boxMass a w -ₕ boxMass (a -ₕ b) (w -ₕ u)) *ₕ z -ₕ rebateSmall a w b u z u t,z,t⟩

def quickTickets(b u a w l e x N:ℕ):Tiers:=
 atomN b fun b => atomN u fun u => atomN a fun a => atomN w fun w => atomN l fun l => atomN e fun e => atomN x fun x => atomN N fun N => 
 let f:=aLevel e l (hazard u) x (midBoth b u a w l) (midDrift b u l)
 payout b u a w N f

def quickMake(b u c v x y N:ℕ)(r:Bid):Coupon:=
 ⟨r.a,r.w,r.l,r.c,⟨r.m,r.e,r.j,r.d⟩,
  quickTickets b u r.a r.w r.l r.e x (splitLevel N r).1,quickTickets c v r.a r.w r.l r.e y (splitLevel N r).2⟩

def maskP (q s y:ℕ):=cond (Nat.ble (q +ₕ 1) s) y 0
theorem maskP_eq (q s y:ℕ):maskP q s y=(if q<s then y else 0):=by
 unfold maskP
 by_cases h:q<s
 · rw[if_pos h,Nat.ble_eq.mpr h] <;> rfl
 · have h':Nat.ble (q+1) s=false:=by simpa[Bool.eq_false_iff,Nat.ble_eq] using (show ¬ (q + 1 ≤ s) from h)
   change cond (Nat.ble (q+1) s) y 0=_
   rw[if_neg h,h'] <;> rfl
def stopP (w u q k:ℕ):=fastMin (w -ₕ u) ((6 *ₕ k +ₕ 5) /ₕ q)
theorem stopP_eq (w u q k:ℕ):stopP w u q k=Tiers.stop w u q k:=by
 rw[stopP,fastMin_eq]
 rfl

def pieceGain (a w b u q k d:ℕ) :=
 atomN q fun q => atomN (stopP w u q k) fun s =>
 maskP q s ((coreP a w s -ₕ coreP (a -ₕ b) (w -ₕ u) (s -ₕ q)) *ₕ d)
def bank2 (b u a w l e x:ℕ)(f:ℕ→ℕ) : Bool × ℕ :=
 atomN (u *ₕ w /ₕ 6) fun k => atomN (f k) fun z =>
 atomN (u *ₕ w *ₕ (2 -ₕ (0) -ₕ 1) /ₕ (6 *ₕ 2)) fun k1 => atomN (f k1) fun y1 =>
 let rebate(q:ℕ):=pieceGain a w b u q k1 (z -ₕ y1)  +ₕ  (0)
 atomN ((boxMass a w -ₕ boxMass (a -ₕ b) (w -ₕ u)) *ₕ z) fun vol =>
 atomN (vol -ₕ rebate u) fun cap =>
 (quickBounds b u a w l e (w /ₕ 3) (2 *ₕ w /ₕ 3) &&
  (decide (y1≤z) && (true)) &&
  Tests.check (fun q=>Nat.ble vol (cap +ₕ rebate (q +ₕ 3))) (u -ₕ 2) &&
  fastNode b u a w l e x k z &&
  (fastNode b u a w l e x k1 y1 && (true)),cap)
def bank3 (b u a w l e x:ℕ)(f:ℕ→ℕ) : Bool × ℕ :=
 atomN (u *ₕ w /ₕ 6) fun k => atomN (f k) fun z =>
 atomN (u *ₕ w *ₕ (3 -ₕ (1) -ₕ 1) /ₕ (6 *ₕ 3)) fun k1 => atomN (f k1) fun y1 =>
 atomN (u *ₕ w *ₕ (3 -ₕ (0) -ₕ 1) /ₕ (6 *ₕ 3)) fun k2 => atomN (f k2) fun y2 =>
 let rebate(q:ℕ):=pieceGain a w b u q k1 (y2 -ₕ y1)  +ₕ  (pieceGain a w b u q k2 (z -ₕ y2)  +ₕ  (0))
 atomN ((boxMass a w -ₕ boxMass (a -ₕ b) (w -ₕ u)) *ₕ z) fun vol =>
 atomN (vol -ₕ rebate u) fun cap =>
 (quickBounds b u a w l e (w /ₕ 3) (2 *ₕ w /ₕ 3) &&
  (decide (y1≤y2) && (decide (y2≤z) && (true))) &&
  Tests.check (fun q=>Nat.ble vol (cap +ₕ rebate (q +ₕ 3))) (u -ₕ 2) &&
  fastNode b u a w l e x k z &&
  (fastNode b u a w l e x k1 y1 && (fastNode b u a w l e x k2 y2 && (true))),cap)

def bank4 (b u a w l e x:ℕ)(f:ℕ→ℕ) : Bool × ℕ :=
 atomN (u *ₕ w /ₕ 6) fun k => atomN (f k) fun z =>
 atomN (u *ₕ w *ₕ (4 -ₕ (2) -ₕ 1) /ₕ (6 *ₕ 4)) fun k1 => atomN (f k1) fun y1 =>
 atomN (u *ₕ w *ₕ (4 -ₕ (1) -ₕ 1) /ₕ (6 *ₕ 4)) fun k2 => atomN (f k2) fun y2 =>
 atomN (u *ₕ w *ₕ (4 -ₕ (0) -ₕ 1) /ₕ (6 *ₕ 4)) fun k3 => atomN (f k3) fun y3 =>
 let rebate(q:ℕ):=pieceGain a w b u q k1 (y2 -ₕ y1)  +ₕ  (pieceGain a w b u q k2 (y3 -ₕ y2)  +ₕ  (pieceGain a w b u q k3 (z -ₕ y3)  +ₕ  (0)))
 atomN ((boxMass a w -ₕ boxMass (a -ₕ b) (w -ₕ u)) *ₕ z) fun vol =>
 atomN (vol -ₕ rebate u) fun cap =>
 (quickBounds b u a w l e (w /ₕ 3) (2 *ₕ w /ₕ 3) &&
  (decide (y1≤y2) && (decide (y2≤y3) && (decide (y3≤z) && (true)))) &&
  Tests.check (fun q=>Nat.ble vol (cap +ₕ rebate (q +ₕ 3))) (u -ₕ 2) &&
  fastNode b u a w l e x k z &&
  (fastNode b u a w l e x k1 y1 && (fastNode b u a w l e x k2 y2 && (fastNode b u a w l e x k3 y3 && (true)))),cap)

def bank5 (b u a w l e x:ℕ)(f:ℕ→ℕ) : Bool × ℕ :=
 atomN (u *ₕ w /ₕ 6) fun k => atomN (f k) fun z =>
 atomN (u *ₕ w *ₕ (5 -ₕ (3) -ₕ 1) /ₕ (6 *ₕ 5)) fun k1 => atomN (f k1) fun y1 =>
 atomN (u *ₕ w *ₕ (5 -ₕ (2) -ₕ 1) /ₕ (6 *ₕ 5)) fun k2 => atomN (f k2) fun y2 =>
 atomN (u *ₕ w *ₕ (5 -ₕ (1) -ₕ 1) /ₕ (6 *ₕ 5)) fun k3 => atomN (f k3) fun y3 =>
 atomN (u *ₕ w *ₕ (5 -ₕ (0) -ₕ 1) /ₕ (6 *ₕ 5)) fun k4 => atomN (f k4) fun y4 =>
 let rebate(q:ℕ):=pieceGain a w b u q k1 (y2 -ₕ y1)  +ₕ  (pieceGain a w b u q k2 (y3 -ₕ y2)  +ₕ  (pieceGain a w b u q k3 (y4 -ₕ y3)  +ₕ  (pieceGain a w b u q k4 (z -ₕ y4)  +ₕ  (0))))
 atomN ((boxMass a w -ₕ boxMass (a -ₕ b) (w -ₕ u)) *ₕ z) fun vol =>
 atomN (vol -ₕ rebate u) fun cap =>
 (quickBounds b u a w l e (w /ₕ 3) (2 *ₕ w /ₕ 3) &&
  (decide (y1≤y2) && (decide (y2≤y3) && (decide (y3≤y4) && (decide (y4≤z) && (true))))) &&
  Tests.check (fun q=>Nat.ble vol (cap +ₕ rebate (q +ₕ 3))) (u -ₕ 2) &&
  fastNode b u a w l e x k z &&
  (fastNode b u a w l e x k1 y1 && (fastNode b u a w l e x k2 y2 && (fastNode b u a w l e x k3 y3 && (fastNode b u a w l e x k4 y4 && (true))))),cap)

theorem checkNone (v n:ℕ) : Tests.check (fun _=>Nat.ble v ((v -ₕ 0) +ₕ 0)) n=true:=by
 induction n with
 | zero => rfl
 | succ n ih =>
   rw [Tests.check,ih,Nat.ble_eq.mpr (show v ≤ ((v -ₕ 0) +ₕ 0) from le_rfl)] <;> rfl

def bank1 (b u a w l e x:ℕ)(f:ℕ→ℕ) : Bool × ℕ :=
 let k:=u *ₕ w /ₕ 6
 let z:=f k
 (quickBounds b u a w l e (w /ₕ 3) (2 *ₕ w /ₕ 3) && fastNode b u a w l e x k z,
   (boxMass a w -ₕ boxMass (a -ₕ b) (w -ₕ u)) *ₕ z)

def bankCore (b u a w l e x N:ℕ)(f:ℕ→ℕ):Bool × ℕ :=
 match N with
 | 2 => bank2 b u a w l e x f
 | 3 => bank3 b u a w l e x f
 | 4 => bank4 b u a w l e x f
 | 5 => bank5 b u a w l e x f
 | 1 => bank1 b u a w l e x f
 | _ =>
  let h:=payout b u a w N f
  (quickTier h b u a w l e x (w /ₕ 3) (2 *ₕ w /ₕ 3),h.cap)

def bank (b u a w l e x N:ℕ):=
 bankCore b u a w l e x N (aLevel e l (hazard u) x (midBoth b u a w l) (midDrift b u l))

def judge (c:ℕ)(r0 r1:Bool × ℕ):=
 r0.1 && r1.1 && decide (r0.2 +ₕ r1.2 ≤ c)

def entry(b u c v x y N:ℕ)(r:Bid):Bool:=
 judge r.c (bank b u r.a r.w r.l r.e x (splitLevel N r).1) (bank c v r.a r.w r.l r.e y (splitLevel N r).2)

def batchRate (B U k z d : ℕ) : Bool :=
 atomN d fun d => 
  let b := d %ₕ 32
  let u := (d>>>5) %ₕ 16
  let n := (d>>>9) %ₕ 262144
  let p := (d>>>27) %ₕ 262144
  let N := (d>>>45)
  let c := B -ₕ b
  let v := U -ₕ u
  atomN b fun b => atomN c fun c => atomN u fun u => atomN v fun v => atomN N fun N =>
  decide (b≤B ∧ u≤U ∧
          let x := cash b u c v (n *ₕ 1000000000000)
          let y := cash c v b u (p *ₕ 1000000000000)
          let zs := (unpack k z).map (quickMake b u c v x y N)
          zs.all (quickFits b u c v x y) = true ∧
          MidAllows b u c v (n *ₕ 1000000000000 -ₕ 1) x ∧ MidAllows c v b u (p *ₕ 1000000000000 -ₕ 1) y ∧
          MidGrid.Quote (117768 ^ₕ 2) b u 292 128 (n *ₕ 1000000000000) ∧
          MidGrid.Quote (117768 ^ₕ 2) c v 292 128 (p *ₕ 1000000000000))


theorem quickFits_eq(b u c v x y:ℕ)(z:Coupon):
  quickFits b u c v x y z=mid_fitsOne b u c v x y z:=by
 simp only[atomNEq,quickFits,mid_fitsOne,quickTier_eq] <;> rfl

theorem batchRate_eq(B U k z d:ℕ):batchRate B U k z d=rateTest B U k z d:=by
 have ht (b u a w l e x N:ℕ) : quickTickets b u a w l e x N=tickets b u a w l e x N:=by
  simp only[atomNEq,quickTickets,payout,tickets,aLevel_eq,boxMass_eq,rebateSmall_eq] <;> rfl
 have hm (b u c v x y N:ℕ) (r:Bid):quickMake b u c v x y N r=make b u c v x y N r:=by
  simp only[atomNEq,quickMake,make,ht] <;> rfl
 unfold batchRate rateTest
 simp only[atomNEq,funext (hm _ _ _ _ _ _ _),funext (quickFits_eq _ _ _ _ _ _)] <;> rfl

theorem bankCore_eq (b u a w l e x N:ℕ)(f:ℕ→ℕ):bankCore b u a w l e x N f =
  (quickTier (payout b u a w N f) b u a w l e x (w /ₕ 3) (2 *ₕ w /ₕ 3),
  (payout b u a w N f).cap):=by
 unfold bankCore
 split
 · subst_vars
   simp only [bank2,atomNEq,quickTier,payout,show Nat.sub 2 1=1 by decide,layers,rebateSmall,Tiers.first,Tiers.valid,List.all_cons,List.all_nil,pieceGain,stopP_eq,maskP_eq]
   <;> rfl
 · subst_vars
   simp only [bank3,atomNEq,quickTier,payout,show Nat.sub 3 1=2 by decide,layers,rebateSmall,Tiers.first,Tiers.valid,List.all_cons,List.all_nil,pieceGain,stopP_eq,maskP_eq]
   <;> rfl
 · subst_vars
   simp only [bank4,atomNEq,quickTier,payout,show Nat.sub 4 1=3 by decide,layers,rebateSmall,Tiers.first,Tiers.valid,List.all_cons,List.all_nil,pieceGain,stopP_eq,maskP_eq]
   <;> rfl
 · subst_vars
   simp only [bank5,atomNEq,quickTier,payout,show Nat.sub 5 1=4 by decide,layers,rebateSmall,Tiers.first,Tiers.valid,List.all_cons,List.all_nil,pieceGain,stopP_eq,maskP_eq]
   <;> rfl
 · subst_vars
   simp only [bank1,atomNEq,quickTier,payout,show Nat.sub 1 1=0 by decide,layers,rebateSmall,Tiers.first,Tiers.valid,List.all_cons,List.all_nil,pieceGain,checkNone,Bool.and_true]
   <;> rfl
 · rfl

theorem bank_eq (b u a w l e x N:ℕ):bank b u a w l e x N =
  (quickTier (quickTickets b u a w l e x N) b u a w l e x (w /ₕ 3) (2 *ₕ w /ₕ 3),
  (quickTickets b u a w l e x N).cap):=by
 simp only[bank,bankCore_eq,quickTickets,atomNEq]

theorem judge_eq (b u c v x y:ℕ) (r:Bid) (h g:Tiers) (x0 x1:Bool × ℕ)
 (he:x0=(quickTier h b u r.a r.w r.l r.e x (r.w /ₕ 3) (2 *ₕ r.w /ₕ 3),h.cap))
 (hf:x1=(quickTier g c v r.a r.w r.l r.e y (r.w /ₕ 3) (2 *ₕ r.w /ₕ 3),g.cap)):
 judge r.c x0 x1 = quickFits b u c v x y ⟨r.a,r.w,r.l,r.c,⟨r.m,r.e,r.j,r.d⟩,h,g⟩:=by
 rw [he,hf]
 simp only [judge,quickFits,atomNEq,Tiers.cost] <;> rfl

theorem joinCore (b u c v x y:ℕ)
    (h g:Bid→Tiers) (e f:Bid→Bool × ℕ)
    (he:∀r:Bid,e r=(quickTier (h r) b u r.a r.w r.l r.e x (r.w /ₕ 3) (2 *ₕ r.w /ₕ 3),(h r).cap))
    (hf:∀r:Bid,f r=(quickTier (g r) c v r.a r.w r.l r.e y (r.w /ₕ 3) (2 *ₕ r.w /ₕ 3),(g r).cap)):
    (fun r:Bid => judge r.c (e r) (f r)) =
      (quickFits b u c v x y) ∘ (fun r:Bid => ⟨r.a,r.w,r.l,r.c,⟨r.m,r.e,r.j,r.d⟩,h r,g r⟩) :=by
 funext r
 exact judge_eq b u c v x y r (h r) (g r) (e r) (f r) (he r) (hf r)

theorem entry_eq (b u c v x y N:ℕ):
  entry b u c v x y N = (quickFits b u c v x y) ∘ (quickMake b u c v x y N):=
 joinCore b u c v x y
  (fun r => quickTickets b u r.a r.w r.l r.e x (splitLevel N r).1)
  (fun r => quickTickets c v r.a r.w r.l r.e y (splitLevel N r).2)
  (fun r => bank b u r.a r.w r.l r.e x (splitLevel N r).1)
  (fun r => bank c v r.a r.w r.l r.e y (splitLevel N r).2)
  (fun r => bank_eq b u r.a r.w r.l r.e x (splitLevel N r).1)
  (fun r => bank_eq c v r.a r.w r.l r.e y (splitLevel N r).2)

def quickRate (B U k z d : ℕ) : Bool :=
 atomN d fun d => 
  let b := d %ₕ 32
  let u := (d>>>5) %ₕ 16
  let n := (d>>>9) %ₕ 262144
  let p := (d>>>27) %ₕ 262144
  let N := (d>>>45)
  let c := B -ₕ b
  let v := U -ₕ u
  atomN b fun b => atomN c fun c => atomN u fun u => atomN v fun v => atomN N fun N =>
  decide (b≤B ∧ u≤U ∧
          let x := cash b u c v (n *ₕ 1000000000000)
          let y := cash c v b u (p *ₕ 1000000000000)
          (unpack k z).all (entry b u c v x y N) = true ∧
          MidAllows b u c v (n *ₕ 1000000000000 -ₕ 1) x ∧ MidAllows c v b u (p *ₕ 1000000000000 -ₕ 1) y ∧
          MidGrid.Quote (117768 ^ₕ 2) b u 292 128 (n *ₕ 1000000000000) ∧
          MidGrid.Quote (117768 ^ₕ 2) c v 292 128 (p *ₕ 1000000000000))



theorem quickRate_eq(B U k z d : ℕ): quickRate B U k z d=rateTest B U k z d:=by
 rw[←batchRate_eq]
 unfold quickRate batchRate
 simp only [entry_eq,List.all_map] <;> rfl

end FastDuet

theorem rateTable {B U k z : ℕ} (last data : ℕ) (hr : Route B U k z)
    (ht : (List.range (last+1)).all (fun i => FastDuet.quickRate B U k z (rateWord data i)) = true) :
    ∀ i, pairPrice B U (rateWord data (i%(last+1))) := by
  intro i
  let j := i%(last+1)
  have hx := List.all_eq_true.mp ht j (List.mem_range.mpr <| Nat.mod_lt _ (Nat.succ_pos _))
  rw [FastDuet.quickRate_eq] at hx
  unfold rateTest at hx
  dsimp only at hx
  rw [decide_eq_true_eq] at hx
  refine certify (k:=k) (z:=z) (rateWord data j>>>45) ?_ hx.2.2
  rw [Nat.add_sub_of_le hx.1,Nat.add_sub_of_le hx.2.1]
  exact hr

end
section
set_option maxHeartbeats 78000000
set_option maxRecDepth 62000
private theorem f0z0 : Route 22 14 13 0xa6e017461f2240878441aff16c0f3153878928fb98fcfbf6b5e9392d51ee040ae1e41aedfdb2889be0c920c48767ab2868f9c1552ed419dc0c296d45953434736606dfb130cd6196430e0a14c060e4406b451a733321aac66e380099b6a02b09fa6e4c9b7f05dfc2c94710706309276b1162b18b9cef5dfecb6248bf5828ba134c368bbbc82827ca0958445186630b699b11826b414d809d8084928341437e9c4aadb2a0b594600ed086c2ee0728035a71be4ba9f172ce8191d40e709ca521c684111fa03a401b2829ce04af8c70de0c801875d667fea1321f0b62817500ac72cb9b037a4f01c04e8da2f35db4904178edfc7406ce03144d48f37ba1791b4162250d8e15634b6c0704d9203ed81c4823dd891d0dc62c0c8a587df9ea55b55e33d5d901ad80bb8b5fb91ee45a32e0530f034c33 := by unfold Route;decide +kernel
def q2aN := rateTable 11 0x2aaaaaaaaaa59845f5e4e200caaaaaaaaaaa9661287acd6d8312aaaaaaaaaa5984abb6b5b60c3aaaaaaaaaaa9510d59d86a03aaaaaaaaaaaa99845bea4e200c9aaaaaaaaaaa6610fccb86a0336aaaaaaaaaa99845bea4e200c8abbaaaaaaaa6618e3b786a0332aeeaeaaaaa998652c9e1a80c7abbabaaaaaa66194d2b388031eaeeaaaaaaa994627da61a80d1aeeaeaaaaaa9918a43386a03a0d f0z0 Kq
def q2aO := rateTable 11 0x2aaaaaaaaaa59848578b5b60c9aaaaaaaaaa96612d608d6d8316aaaaaaaaaa5984a1eb35b60c6aaaaaaaaaa699124508d6d844eaaaaaaaaaa59848578b5b60c8aaaaaaaaaa966117d79388032eaaaaa6aaaa59849810b5b60adaaaaaaaaaa965114d2b3880336aaaaaaaaaaa54449f0ce200e8aaaaaaaaaa965114d2b3880332aaaaaaaaaa59848578b5b60c7aaaaa9aaaa9661215e2d6d82b8d f0z0 Kq
def q2aP := rateTable 11 0x2aaaaaaaaaaa5444ee24e200ebaaaaa6aaaa6991237bed6d8441aaaa99aaa9a644a37c35b612aaaaaaaaaaa965122bd2d6d832aaaaaaaaaaaa5444e18ce200eaaaaaa66aaa69912e946d6d84aeaaaaaaaaaa5944534ace200d1aaaaaaaaaa965117d79388033aaaaaaaaaa9a6448af4b5b6111aaaaa99aaa966134bf2d6d82aeaaaaaaaaa9a644a1eab5b6112aaaaa9aaaa96612e112d6d82b0d f0z0 Kq
def q2aQ := rateTable 11 0x2aaaaaaaaaa654498b5b5b60e5aaaaaaaaaaa9511386338803b6aaaaaaaaa9a54449084e200f0aaaaa9aaaa965122bd2d6d8336aaaaaaaaaa65449ec8b5b60e46aaaa666a6695128df0d6d84a2aaaaa6aaaa59448af4b5b60ccaaaaa6aaaa69912c9eed6d843e6aaaa666a65944bf1b35b60afaaaaaaaaaaa95113b8938803b2aaaaa6aaaa59448af4b5b60cb6aaaa66aaa699128df0d6d84a4d f0z0 Kq
def q2aR := rateTable 11 0x2aaaaaaaaaa65449e31b5b60e6aaaaaaaaaa695112a8986a03beaaaaa6aaaa59448af4b5b60d0aaaaa9aaaa965122bd2d6d833daaaa999a99a544a37c35b6127aaaaaaaaaa69511386338803beaaaaa6aaaa59447394ce200d0aaaaaaaaaa995122bd2d6d839eaaaaaaaaa9a5444e18ce200eeaaaaa6aaaa6991300c8d6d843aaaaaa6aaaa59448af4b5b60ceaaaaaaaaaa695112bf738803c8d f0z0 Kq
def q2aS := rateTable 11 0x2aaaaaaaaaaa5448af4b5b60eaaaaaaaaaaa695122bd2d6d83c6aaaaaaaaaa65448af4b5b60e9aaaaa9aaaa965122bd2d6d834aaaaa9aaaa9a544dd6235b610d6aaaa66666695128df0d6d849aaaaaaaaaa9a5448af4b5b60f2aaaaaaaaaa69512620ed6d83ceaaaaa6aaaa59448af4b5b60d19aaaa999999651287acd6d82ceaaaaa6aaaa594480d6ce200cfaaaaaaaaaa995122bd2d6d83a0d f0z0 Kq
def q2aT := rateTable 11 0x26aaaa666665944dce1b5b60b1aaaaaaaaaa995122b6938803a6aaaaa6aaaa5944848f4e200d2aaaaaaaaaa695122bd2d6d83b6aaaaaaaaa9a5448af4b5b60eeaaaaaaaaaa695122bd2d6d83b2aaaa9aaaa9a544e342b5b610caaaaaaaaaa695122bd2d6d83beaaaaaaaaa9a544627fce200f1aaaaaaaaaaa95122bd2d6d83adaaaa999999a5448af4b5b6125aaaaaaaaaa695122bd2d6d83c0d f0z0 Kq
def q2aU := rateTable 7 0x2aaaa99aaa9a544de0eb5b6107aaaaa66aaa69513783ad6d8421aa9a99999995448578b5b6123aaaaa66aaa69513783ad6d84266aa6a666665944da72b5b60b2aaaaa66aaa69513783ad6d842aaaaa9aaaa9a544e342b5b610b6aaaa66666695122bd2d6d8490d f0z0 Kq
end
end Aster71.Contact.MidPair.Duet
end
set_option maxHeartbeats 78000000
set_option maxRecDepth 62000
noncomputable section
namespace Aster71.Contact.MidPair.Duet
private theorem f1z0 : Route 24 14 13 0xd8f526467632602348117281282ccf8466fe0aedb8423d87d7d4b12ff1ca8100407bfc2a2b7a7a21cfe04b5381e13c23255181699db0061502e1d64bc8bbb0e58841afaa0b5a5115428bcab44d4029c013f2bbf9985c86ee2e0aee005060489f695e517cab015b00a4e89cae58e43dd26054ab02a2756c7392f26f0b480c5805dcdcafbbf742464282eaf418524a03b99812afa50068b031a606718e3a13c490180f60d070502cccc09008ee035301918ab379b5d0a2fbe0bf0586a562b0ad96045a56901d2c0db2a5fc7ece85f0070665ec3a8005a3952f214b0f00c8205d5ce84af97428c8202aff8192cdb7161570ffb3f8059b0299434c88f3912f71c12e2f0b4f4d8fbd6bc78fc3e035a0185e2a207a5d0b8a1c0ae5a86af46bce055e38101801b200c149916a00e85aa98055ce435b44 := by unfold Route;decide +kernel
def q2aV := rateTable 11 0x2aaaaa6666595445eaace200ccaaaaa99999655119d29388032eaeaaaaaa659546674a4e200caaeaaadddd995518e7b386a03aaaeaaaaaa659546674a4e200c9abaaaaaa99655190ee186a0336aeeaaaaaa59546674a4e200c8abbaaaaaa965518b8af86a0346aeeaaaaaa595463d7361a80ccaebabaaaa9655195d3d86a031fbfabaaaab655462bee61a80e8efeaeaaaad95518aeafc5203a0d f1z0 Kq
def q2aW := rateTable 11 0x2aaaaa666659544c71cb5b60acaaaaa6666695512b7c2d6d844ebaaa99999a5546e74fb5b612daaaaa999996551251d2d6d8326aaaaa666659544c47e35b60c5aaaaaaaaa995511603338803a2aaaaa6666595445eaace200cdabaaa999996551a9c32d6d82b6aaaa99999a5544ae09b5b6114aaaaa9999965512c39cd6d831aaaaaa6666595449474b5b60c8aeaaa666669551ab88ad6d8454d f1z0 Kq
def q2aX := rateTable 11 0x2aaaa99999a5544b25435b612aaaaaa6666695512731ed6d8442aaaaaaaaa655445cc64e200ebaaaaa66666955130fd6d6d84aeaaaaa6665955445eaace200d1aaaaa66666955126732d6d8446aaaaa6666595449474b5b60cbaaaaa66666955139d3ed6d84b2aaaa99999a5544b0c2b5b6112aaaaaaaaa995511603338803aaaaaaa6666595449474b5b60caaaaaa99999655138752d6d82acd f1z0 Kq
def q2aY := rateTable 11 0x2aaaaaaa66655449474b5b60e8aaaaaaaa69555116ff338803baaaaaa666665544a7b1b5b60e5aaaaa99996655126732d6d8336aaaaaa666655449474b5b60e7aaaaa9999995512b712d6d8392aaaaaaa9a655445bfcce200edaaaaa6666695512c950d6d84a6aaaa99999a5544bc1fb5b610faaaaa999996551337ccd6d82beaaaaaaaaa655445cc64e200ecaaaaa99999655126732d6d8330d f1z0 Kq
def q2aZ := rateTable 11 0x2aaaaa66659554499ccb5b60d0aaaaa6666955511645138803caaaaa9999a555445bfcce200efaaaaa66669555115c7b38803c2aaaaa66659554499ccb5b60cfaaaaa6666995512c18ed6d83d6aaaaa66659554481ab4e200d0aaaaaaa669555113c4f86a03beaaaaa66659954499ccb5b60ceaaaaa6666695512c950d6d84a2aaaa99999a5544d03235b610eaaaaa99999955129ec6d6d8398d f1z0 Kq
def q2a0 := rateTable 11 0x2aaaaaaaa65554499ccb5b60ecaaaaa66669555126732d6d83c6aaaaaaaa65554499ccb5b60ebaaaaa99996555126732d6d834aaaaa9999a5554499ccb5b60f2aaaaa66669555129d6ed6d83ceaaaaaaaa65554499ccb5b60eaaaaaa99996555126732d6d8346aaaaa6665955448faa4e200cfaaaaa6666695512c950d6d849eaaaa9999a55544b04835b60f4aaaaaaa999555126732d6d83a4d f1z0 Kq
def q2a1 := rateTable 11 0x2fffaeaaa9a5546c83f9388113aaa6a666695551251d2d6d8492aa9a9999a555449474b5b6125aaaaa99996555124d8b388034aaaaa9999a5554470964e200f1aaaaa66669555126732d6d83beaaaaa66665554498f0ce200e9aaaaa66699555126732d6d83baaaaa9999a5554499ccb5b60f0aaaaa6666655512c950d6d849aaaaaaaaa65554499ccb5b60edaaaaa9999655512c39cd6d82d0d f1z0 Kq
def q2a2 := rateTable 3 0x2aaaaa666665544f51693880e5aaaaa9999965513d45a4e2031aaaaaaaaa595544afda13880d5efbeeaaaa69551b209a4e20448d f1z0 Kq
end Aster71.Contact.MidPair.Duet
end
