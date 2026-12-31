import ProximityPrize.SubmissionLower.EntryRiseLeaf16
import ProximityPrize.SubmissionLower.EntryPairReject
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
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
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 78000000
set_option maxRecDepth 62000
noncomputable section
namespace Aster71.Contact.MidPair.Duet
section
private theorem f115z0 : Route 22 9 8 0x76eb5362a2bcf831fa1310dcdf05b849a6410c371e46899339eadb133d4e81a4a096eff52a674257bddc5e1802361713d67ed88e25740d1c0485f3b0f0220b2560c2ba119142e4cf6126a41f4ba061a821245585a2901ba9e7135e8c817aa54577351ec0cc83224109e9af22257f0a3ce08d0f042104a8e20190e68c340f4704fde9691f8bc5573ac291901432f571730c46c8b6a0704024125ad1fb1dad9822113af094112ed83a6431ee4c04aa0175de9d7554f19ac9d0abefc61a0a := by unfold Route;decide +kernel
def q2cW := rateTable 11 0x2b9a55554608d2b5b60cbae695555181d413880332ada555546067b61a80cdab69555518180d86a0332ada55554607504e200cdab665555181f3f388033aada55554608a435b60cc7b695555182226d6d8335ed995554608194e200d07b665555182226d6d8339ed995554604dee1a80d17b665555182226d6d833c8 f115z0 Kq
def q2cX := rateTable 11 0x2a9a5555440993b5b60c8aa695555101e91388031ea9a55554407cfce200c8a7695555181f3f3880326b9a555546093335b60c9a7695555181f3f388032aba65555460fb4b5b60abae695555182454d6d832ab9a55554607cfce200cbae695555182c00d6d82bab9a5555460de635b60acae6955551830a4d6d82b48 f115z0 Kq
def q2cY := rateTable 11 0x3be59555461546840a88dbf6955551830181434acbce99555480fb1840a88ef0a65555203d0e102a23fc299555480ed5840a890f0a6555528399e102a246aa55555440fc035b60b1aa9555551040e0d6d82c2aa55555440af9b5b60c4aa655555102d2ed6d8316aa55555440e4835b60afaa65555510278ad6d831c8 f115z0 Kq
def q2cZ := rateTable 11 0x2a995555440e3a9388090aa9555551065c64e202beaa5555544197193880aeaa655555103bb04e2023eaa5555544197193880adaa655555103e764e2023aaa5555544197193880acaa955555106e864e202aaaa5555544197193880abae695555184f2a4e20322ada55554613ca93880c9be965555188a8a102a2308 f115z0 Kq
def q2c0 := rateTable 3 0x2ae595554631f5840a88aae96555518ad1e102a22ea995555440d8b9388091aa9555551065c64e202c08 f115z0 Kq
private theorem f115z1 : Route 26 14 13 0xbf20d746cd428085684347553126115445bd2a4b54fbed346c563930be1a836161ad12cb674d886e7921033da686e631d10dc16f701419e30c95546b19b433b154074b3e31c005a6b88d8adef5e09bb84afd8302ff2098c4b02886592d63aafb476e52b6b205a242bb3fd2771108f65791665a0b30f26af36b42781e001c9e0de8eeac5d07e51d2406dd1439dd82fb721a12f31480e2306d43d4c08bbf293bec34ee51cb5c570154c4920098043b020878246fd5e0c876e0f75508a066d4923624691ab023a810fab55189cf06a52207fa18488916ff3ab0223a2080f6a074c0ea5efb762ff0b035f7a1f60a3a9e6d7906e6a006a8031f7b581e03a14b9d416dc80d89e1288bac07eb45c039501aa9035fcfdd0b6c760c11f07462ae95925e3c4a5701c040ca5994f160e859e5805ae0837775 := by unfold Route;decide +kernel
def q2c1 := rateTable 11 0x2aaaa6666659684f51693880c8aaaaaaaa9665a12bf684e20356aaaaaaaa599684affa93880d6aaaaaaaa9995a154c621c49b8eaaaaaaaa9a5684bcdb93880f2aaaaaaaaa695a12f3dc4e203ceaaaaaaaa9a5684bd1293880f4aaaaaaaaa995a154c621c49ba3aaaaaaaa9a5686bd2e13880f5eaaaaaaaa695a1af5264e203dbaaaaaaaa9a5786bd6513880f7beaeaaaaa695e1b209a4e20448d f115z1 Kq
def q2c2 := rateTable 11 0x2aaaaaaaa65968486a5b5b60c9aaaa99999965a121a96d6d82baaaaaaaaa659684a31835b60c6aaaaaaaa9965a121a96d6d8322aaaaaaaa65968486a5b5b60c7baaaaaaa9965b1a8c60d6d8312eaaaaaaa6596c6ace3b5b60c3aaaaaaaaa965a119135388032aeaaaaaaaa59686644d4e200c9baaaaaaaa965b1991353880322aaaaaaaa665684fa6f93880e8aaaaaaaa9995a13d45a4e2039cd f115z1 Kq
def q2c3 := rateTable 3 0x2aaaa6666659684a31835b60b3aaaaaaa99995a13c35e4e2038eaaaaaaaa6656849ff5b5b60e4aaaaaaaa9965a12dabcd6d8314d f115z1 Kq
end
section
private theorem f116z0 : Route 13 10 14 0x147964d07d272e0a19033d9ea606b5f29c4181f38c0ca43282bf66639fc71041d81543e52d3f0f4f83920bfc145584c611f6301b722a81616074804c6285745e78e03c0021e06aa9d29178d0ce2c092103036353a3a39257b4c17c820c9f4d3d7bcb863b93203dd81450aa8b379c1195da09bb10561b2b54595a2fd3c701ab008e965826e6dc7c1e7042c14265ef40e402c17077200a8e03794ae6b216a3663a019b4a0f0b92ec46958af1a1404f5019dd759e01b518ed6c0bbed0712c5668a6b05394be02e880f3fe2d70a1b0e819206e2b843870d698858281081018d808078596084d88273103964c23c6d44abd2c12eb2d80b52039e5e8e9b86c383f20198461047faaf809608f9a4c061e01ebba5f298b61d5d7c0d7d108b3c9d22a0b0446eec035d010ae2bd8d0db108d02073f984c14e8c4585a1f49b301ca808c7715401cdc8461903c854289b8 := by unfold Route;decide +kernel
def q2c4 := rateTable 11 0x1a9aaaaadaaa9bc60ab435b60c96a6aaaab6aaaaf182a88d6d8321a9aaaaadaaaabc60dea35b60c56a6aeaab6aaa6b182892d6d8391a9aaaaadaaaabc609a44e200c76a6aaaab6aaaaf182ae0d6d831da9aaaaadaaaabc60c0b35b60c66a6a7aab6aaa6f18263cd6d8395a9a9ebadaaaaa0804d2e1a80e86a6a7aeb6aaa6f18255cd6d8399a9abaaaeaaaabc60ce035b60c46a6aeaabaaaaaf183644d6d830ce f116z0 Kq
def q2c5 := rateTable 11 0x1aaabaaaeaaaabc6105a13880c46aaaeaabaaaaaf1841684e2030da9aaeafdaaa9bc60c4b13880e39aaaeabfaaaaac20c7d6102a229aaaaeafeaaaa8c80c4393880e49aaaeabcaaaaac20ad1e102a22e7676aaa9aaa9b86181d93880aa6a6aaaab6aaaaf1857b64e2031da9aaaaadaaaabc615ed93880c6969daaaa6aaa6e184222d6d82ada9aaaab9aaa9bc60a6a4e200c96a6aaaab6aaa6f1829a93880320e f116z0 Kq
def q2c6 := rateTable 1 0x27676aaa9aaa9b86147093880ab6a6aeaabaaaaaf1841684e20314e f116z0 Kq
private theorem f116z1 : Route 11 14 15 0x3782bda910126412ea085b885698ac03979b0439742352214ecb2d0831fc2077e035316bd1ce5f18233e1a0a78e360494839683f1b2903ad41a21fda4dc0f8c2e9c0c78fc70de358752b31e5c0781a300b91ce826137c55d320570c83262da1b26590ea92ac0a39049176672383c21845821e9b141de5a8f70c471ad2e04e3822a0c247609e10ff860fead899410865356236825d023640f823d874e2ec783e60713f8451eb4bbefb21a3df4015f20992dac7ea4784ee76044e742af93aa879190c77bb80b7104f3ca78eb6bc27fb6823536166d15b3714c05f326c045a81df88a434f9d8fdd4e0d36a088cae84b99622caa9c025280fc6d985782ec81e6e06f1b848acd727deaf150ef500f3c066c18a4fa6743758202cd6c1dd93a33e81909b4ee80b8904c92d716a9bc2743b821788167a9943ad6c447eec8053b821967bbe0f5d92740c0e80f89ec72adc43601c957f024280e62d162110ec710eb0635184601b := by unfold Route;decide +kernel
def q2c7 := rateTable 11 0x166666a6a6a666644c8a393880c45a9aaaaa6a99a6913228e4e203a166666a6a6a666644c8a393880c35a6a6aaa6a66a6613228e4e2040d69a9aaa9a99a9984c8a393881045a6aaaaa6a66a6613228e4e2041569aaaaa9a99a9984c8a393881065a6aaaaa6a66a6613228e4e2041d69aaaaa9a99a9984c8a393881089d9dbebead9aaa91a28ae102a21676b6fafab66aaa4677cd040a8879dadbebead9aaa919f9ec102a218f f116z1 Kq
def q2c8 := rateTable 11 0x16a6aaaaa6a66a644450d4e200c86f73b0bcbfa7bba2026a44e20511a2e3f0f2e1eeee8a093f13881465a9aaaaa9a99a991325764e2038d65a66a6a69a66644c8a393880c75a9aaaaa9a99a9913228e4e2039165a66a6a69a66584c8a393880c85a9aaaaa9a99a9913228e4e2039566666a6a6a666644c8a393880c65a9aaaaa6a99a6913228e4e2039966666a6a6a666644c8a393880c55a9aaaaa6a99a6913228e4e2039cf f116z1 Kq
end
section
private theorem f117z0 : Route 12 14 13 0x8602b7246bd1a083043a7d11b2d510dc32161defa4f52147bf6036220a2202de014ad24b774b82a83be8a26e657dac2ad515a905adb811c708099d672173f4903c83d562228d0d4a816d47c6b3008ec04041835c1ddfa3cfe81e29611778c90414683b6af403aac1a5ec18f3d4f8e6f6e0c234073edb6d52d321c7ec38175a0a6654a02fc7a59fc584bea82e0fe32d85d90db84a00b9a0525966d4c63c34615824ff816f79d4c758b866386c02d6813bcd33a569c0c00be08c0c059038971ec5c2fd5210167809ab99a5e4ee05ac870443c42c18f5279fae167dbf00ba204f62cfab42702e33a022c6816d85229ed970aa041c05a50261d35fcb8b81744f4109d60b0e65703d2b84c6338032a0149a7a15011c8cbcd008e69060b96e692b5e1eb29f0204c0cf8d9d08e6e8723660599fc3ea99 := by unfold Route;decide +kernel
def q2c9 := rateTable 11 0x16aa6aba6aaa586990335b60c656a66ab66aa6619f87338804956aa6aba6aaa5867c90b5b60c95aa9aae9aaa9619f242d6d83216aa6abdaaa9a463fa8ce200e85aa9aae9aaa991a8b3ad6d830d6aa6aba6aaa646990335b60c45aa9aae9aaa9619f242d6d831d5a99aad9aa9986817cb5b612356a66ab66aa661a05f2d6d84925a9aabd9ab9986817cb5b61255aadaafdaaed9188d1386a03a0d f117z0 Kq
def q2da := rateTable 11 0x15a9aab99aa9a46d78735b610456a6aab66aa691b5e1cd6d841576a76ba76aa6467c90b5b60e85da9dae9daa9919f242d6d83a576a76ba76aa6467c90b5b60e756a6aab66aa691b525ad6d84195a9aaad9aa9a46d496b5b610756a6aab66aa691b525ad6d84215a99aad9aa99867e1cce2012356a6aab66aa661b525ad6d84255a99aad9aa99867e1cce201245aa9aae99aa961ab268d6d8314d f117z0 Kq
def q2db := rateTable 4 0x5da9dae9daa9919e97538803a55a9aab99aa9a46d78735b61035da9dae9daa991a5782d6d839176a76ba76aa6468fcdb5b60e65da9dae9daa991a3f36d6d8394d f117z0 Kq
private theorem f117z1 : Route 17 14 21 0xb1f617c54579f12ef888aff9f790d26879ec533c4e1e7846216e3d28ad580852c3bc29ce75a3913ba672361b2efcdfbadb65d9397704336e16ffce65c9946902700c9bdf5d60a9b5cf2e095e94c0f3406e9f4ac97b21ad1cfa38ec79ca26acd2296e47fd6d0660c2e6ed54aa470934c3c1733b0c2b3e4983db722b49e02eae15867aed41282903060a8da65b8e7a8de45a90caca0113407e40242dec4035390c3ccbd21d041a3bb6cc826fea069382fde62b6ab5f14489016c150ce46e9adde663f85df030a0163ea9024a4f8974cb0a800060a4258e78b11f0634012140831009641d7837ea303d3e823b55b502b978f310b406c8030bbb4d086ba16a0341686d0d50f557830bc74f41a03350172a622633dd0a586c0aa5d06652ca32105c38ffe80159c09acbdef7a8e047b0504664c2ae6671179ae1b8bfd00bb4054152b76f672260528261e6177e23d6ca970d774bc060f02b2ca5b22a39149064135f20c19850e654b467561c023a80fadbb63cb1b874ca007034046b888ce7d5a3240640124007f741a2d0adc3def30386b824141797792e17dc6400c6e056cc0c4c75722960702675618d0c2adc2978b85be006e002f76a451a73a16cfe014ed70da0cd74838b857f7b802fe8146f5a60149c89eaf208f8e85e77ca21275e29443c01c3c0bc01d15090e85c3a1052aec36ae3 := by unfold Route;decide +kernel
def q2dc := rateTable 11 0x1eeefeffafbeaaaaaaaa5460a891388146aaaaeadadae999aaaaa951a50c2102a216aaabab6aeba6666aaa5d468d82840a886aaaaeaeabae9999aaa96519cb2a102a22aaaababaaeba6666aaa59466c1c840a88baaaaeaeabae9999aaa9551995ba102a232aaababaaeba6666aaa55465ec0840a88dadddedeadae999aaaa9751a28ae0c1f9b6f777b7af77a6aaaaaa65468bd70307e6cddddedededeaaaabbaa951a360a0c1f9af7777f7b7b7eaaaf776a5469ade8307e69ddddfdededfaaabddba951a3cb80c1f9a95 f117z1 Kq
def q2dd := rateTable 1 0x2aedefaeaeaeaaaaaaaa5460af31388144ebbbf7bebefaaaaaaaa95182af84e205155 f117z1 Kq
end
end Aster71.Contact.MidPair.Duet
end
end
section
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 78000000
set_option maxRecDepth 62000
noncomputable section
namespace Aster71.Contact.MidPair.Duet
section
private theorem f118z0 : Route 34 13 9 0x84d6e6c7fdfaf033941e0671d72cf088e28b12e8806f8fd651e8343d242d0162e0bf65880eba80381d90788d22bc71aa3185a1b0638c0bc605eaea40aeb3f1c89b03913b1631110fc4cccbedd0404f1026d6427dcadf0a2c861642d897f0efc7c86459ecc7028f813b9a5f59b4f45d5a40aa91c4e52b75006312a917681162085f44cf0b9782af270448fc21e5e2aacfd9143e3e009f604b76e46f513d19966425029134ee560960c89ab41a0537026b9aa11245e8e2fc21272889fd66dd34c6048ae0801fcc0ea2b56ebf2ec7feec06da683d687 := by unfold Route;decide +kernel
def q2de := rateTable 11 0x8bb664dd4e8026840a88822ed990953a360a102a2188bae64dd4e7978840a88922eda90953a50c2102a2148bae64d94e72ca840a88a32eb9906529b072102a22ccbaa64d94a5a1a840a88e32eb990652995ba102a230cbaa64194a5ec0840a88d22eda90953a5e1e0c1f9ac87faa4e55499330307e6a32ceb9095526b7a0c1f9a49 f118z0 Kq
def q2df := rateTable 10 0xfbaa69c55233cba4e20463faaa58d5485a1a840a89122db993752a4a140c1f9b8beea5cd5485a1a840a8903cba9905521604a4e202388bb664254a94308307e6d3cba970552145924e2023cf22a6415485a1a840a88f3fba97355212ada4e2024087b664e54e95dc0307e6c22ed990953a1b52102a21c9 f118z0 Kq
private theorem f118z1 : Route 18 11 11 0x2a1f91c13b9a7420130c52e276086435c0f5c7b7c42f1c3570fd2dc93dd2c0e8e056b26aa7caa1353516347be94ff52c068b6c44f68f0659c25d5f10299105cb7a215b3b49692a75f14b4204244827e80ecb9e85dd77ecc08107b4843c2c1adc849a0f29bcc13120725476608dbe66ba5c381ab1dbd895b394cc7294e2080e0303adb1a679eabd13416e800cc0b0847db68365e2d048f81b1c1d3bbecf98b11b0c9c60741e86f7beb119e9c1819300941528a15e7885e71843f3628060a8aebd80c676e009f603a1cb50e2e3a3cac741a31a0fd8d57c3fec05b56c2056001e9253739edd1e22500d86288731893b4d602a3cd3029780e64e17bfa2e8de89b065bec40695 := by unfold Route;decide +kernel
def q2dg := rateTable 11 0x1aa99aaa99544637db5b60cc9aa6aaaaa551314964e20315aa9aaaaa9544c52593880c66aa6aaaaa551314964e2031e6aa6aaaa9544c26793880c39aa9aaaaa5513099e4e203126aa5aaaa55448962b5b60c39aa96aaa95511fe5cd6d8311aa99aaa99544316161a80cd6aa66aaa65510ac7186a0331aad9aaa995462795e1a80ea6af6aaaea5518365186a03a0b f118z1 Kq
def q2dh := rateTable 11 0x1aa9a6aaa5544c52593880ad6aa69aaa95511d856d6d82b5aa9a6aaa5544c52593880ac6aa99aaa9551314964e202adaa99aaa99544450d4e200cb6aa66aaa655118df6d6d8325aa9a6aaa5544637db5b60ae6aa99aaa9551318f64e202a9aa99aaa995443c6dce200cc6aa66aaa655118df6d6d8329aa99aaa995443c6dce200cd6aa66aaa655118df6d6d832cb f118z1 Kq
def q2di := rateTable 11 0x1aa9a6aa9954497a435b60af9aa96aaa65511ffc0d6d8319aaa66aaa5544ab85b5b60ab9aa66aaa655118df6d6d831e6a99aaa99544450d4e200c86aa69aaa955124336d6d82b26a99aaa995443c6dce200c79aa66aaa65511143538803266a99aaa99544637db5b60c86aa69aaa6551314964e202bdaa9a6aaa5544c52593880ae6aa66aaa6551114353880328b f118z1 Kq
def q2dj := rateTable 0 0x9aa96aaa655124e1cd6d8314b f118z1 Kq
end
section
private theorem f119z0 : Route 17 12 15 0x2cbce1c13b9a741f530c7135450f0c347d8ac7adf030389d73ffad492370809df03d6a5a6272e01683f2241ac0f31a6d6bac6c4524250639c272b052b5d70500afd156ed09ec5c52fdeb520d89b827f20ffd9cd6f4b7e6e4e2081f86424a2a7b33da0fac5cc10e906bf31669bbbe2f99943551e1c5611641a6cc782ba8077202f4ad3a26b9e95275016d038c8c1ca55926839d14a046d01bd8f9b57eaf8c8bae0d3b1c7726f4c3fe331bec3c81d0e0b88aeccedf7a532580568e431ec6a6f28598d886040ee505d3a86b1e3bd2a3afc2b71e19531d879accc6947960804831c9cbdc605e97d2b416d680d97429ca6c6832b744047ec1c1411997e2f8d51410cc9507be465d6f43318857d820220c6c8ae7d507a62482059708371d725293d88bb896c0ae9042be0592f13b2211401dc2912a449e3590bc583296046d01aca024aea1d0de3b80bd69878fb8b4b085a288137017e408e9dde3836dc486e503d9d828cf6 := by unfold Route;decide +kernel
def q2dk := rateTable 11 0x1aaaaaa66aaaaa644c73d93880ca6aaa6a666666696131cf64e20395aaaaaa65aaaaa644c73d93880cb6aaa6a66666a696131cf64e20399aaaaaa59aaaaa584c73d93880cc6aaa6a66666a696131cf64e2039daaaaaa59aaaaa584c73d93880cd6aaaaa66aaaaa96131cf64e2033abbaaaa6aaaaaa6462950938808eaeebaaaaaaaaa9918dab2102a232bbbaaeaaaaaaa6462ffe840a88daeeeabaaaaaaa9918ad62102a238f f119z0 Kq
def q2dl := rateTable 11 0x26aa6666666665984bfde93880ac9aa99999999996912ff7a4e202ae6aa6666666665a44c0f693880aa9aaaaa999aaaa99131cf64e2031e6aaa6a666aaaa644c73d93880c69aaa9a9999aaa99131cf64e203166aaaaa666aaaa644c73d93880c89aaa9a9999aa99912ff7a4e20311aaa999999999a644c09893880e39aaa9a9999aa99912ff7a4e2030e6aaaaa66aaaaa644c73d93880c96aaa6a66666669912ff7a4e20390f f119z0 Kq
def q2dm := rateTable 8 0x6aaa6a9966aa69910f4f5388033a6aa9aa65aaaaa6443d3d4e200cb9aaaaa996aaaa9910f4f53880329aaa9aa659aa9a644349dce200cd6aaa6a996aaaa9910d27738803326aaaaa66aaaaa6443d3d4e200c99aaaaa99aaaaa9910f4f53880322aaaaaa6aaaaaa64426f1ce200c79aa99969999996612ff7a4e202b4f f119z0 Kq
private theorem f119z1 : Route 13 13 13 0x99b4c6846bd1a03cb018cef12fd40fce3e150ded00651d77cf3a312218e1014a408a084d0a437856bd5047bfa23d4a3dcec5810699a808c003b57b4e5963b281e1c1d3b30fa509473b6c47d284404c282031bb6a541d971a480f81008985ce787a5e3be86901db80c95a940aece88f41505e4c03666c54e442f1ccaef80dfe05d950f6511724263f02b9001973da472f178de438806ce02da4649484b927078414aab0c87b5f8a1eb867eb62035301629424aa41c92018409e82862b2ec34cf5c30d2eb019500a71ddfb376e0831bc04a1802f09959343ad170c6d80a90044f94fd6186e3641781e6361398124e2b970aee760062d0276bd5b94038226b74112780b4335571ccb84f345a034e01495eb72071c12abbe08e2905f5ca8f4a15a206e3c015b4084da10813ae0688690390cc27900 := by unfold Route;decide +kernel
def q2dn := rateTable 11 0x16a9aab999e99467070b5b60ca5aa9aae697a6519c1c2d6d83256aa6ab9a6699468ce335b60c45aa9aae69aa6519c1c2d6d83216a9aaae59aa5467610b5b60eb5aa9aae69aa6519c1c2d6d831d6aa6ab9a66994696aeb5b60c35aa6aab96aa9518dd6338803a16a9aaae5aaa5463758ce200ea5aa6aab666a9518e08938803ad6a9aabd9aaa5462e0f61a80ea5aa6aaf66aa951886d386a03a0d f119z1 Kq
def q2do := rateTable 10 0x5aa6aae966a9519d64338803a56aa6aba59aa546894db5b60e65aa9aae996a951a2536d6d83956aa6aba65aa5468f60b5b60e45aa6aab966a9519d842d6d839d6aa6ab9a669946a07a35b60c55aa6aab966a9519d842d6d83a16a99aad99aa546cc1b35b61035aa6aab966a9519d842d6d83a56aa6ab9a6699468ce335b60c65aa6aab966a9519d842d6d83a8d f119z1 Kq
end
end Aster71.Contact.MidPair.Duet
end
end
