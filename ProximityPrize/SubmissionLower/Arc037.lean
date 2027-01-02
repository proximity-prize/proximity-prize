import ProximityPrize.SubmissionLower.LinearFlexField19
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
section
section
/-! A finite test sufficient for the full quotient tariff at every possible contact. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{δ:ℕ}
def hot(a w m:ℕ):=
 let n:=max m (a+2*w)
 decide (aFL a w n≤n*aiJ a w-aFQ a w)
def aTF(b u a w m e δ:ℕ):=
 decide (b≤a∧u≤w∧w≤a∧w-u≤a-b) &&
  hot (a-b) (w-u) m &&
  aaq.check (fun j=>decide (aFL a w (m-e*j) ≤
   δ+aFL (a-b) (w-u) (m-(e+1)*j))) (b+u+1)
theorem aTE(ha:w≤a)(h:hot a w m=true):
  ∃n,m≤n∧adI.Balanced a w n:=by
 let n:=max m (a+2*w)
 refine⟨n,le_max_left ..,le_max_right ..,?_⟩
 have hd:1*a≤n:=by unfold n;omega
 rw[aFM ha,aGl ha hd,one_mul]
 exact of_decide_eq_true h
theorem aTG(h:aTF b u a w m e δ=true):
  adI.aKn b u a w m e δ:=by
 simp only[aTF,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨hb,hu,hw,ht⟩,hg⟩,hj⟩:=h
 refine⟨hb,hu,aTE ht hg,fun j h=> ?_⟩
 rw[aFM hw,aFM ht]
 exact of_decide_eq_true (aaq.checked hj (Nat.lt_succ_of_le h))
end aaa.Biv
end
end
end
/- AsterWeightedPoints71 -/
section
/-! Arithmetic of integral affine and convex interpolation along a closed interval. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
def aTy(p q a b c:ℕ):=(p+q)*b=p*a+q*c
def aTx(p q a b c:ℕ):=(p+q)*b≤p*a+q*c
theorem weights(hl:a≤b)(hh:b≤c):∃p q,0<p+q∧aTy p q a b c:=by
 obtain⟨s,rfl⟩:=Nat.exists_eq_add_of_le hl
 obtain⟨t,rfl⟩:=Nat.exists_eq_add_of_le hh
 by_cases hz:0<t+s
 · exact⟨t,s,hz,by unfold aTy;ring⟩
 exact⟨1,0,by decide,by unfold aTy;simp;omega⟩
theorem aTy.below(h:aTy p q a b c):aTx p q a b c:=h.le
theorem aTy.fixed(p q u:ℕ):aTy p q u u u:=Nat.add_mul _ _ _
theorem aTy.add(h:aTy p q a b c)(k:aTy p q i j l):
  aTy p q (a+i) (b+j) (c+l):=by
 unfold aTy at *
 rw[Nat.mul_add,h,k]
 ring
theorem aTy.scale(h:aTy p q a b c)(v:ℕ):
  aTy p q (v*a) (v*b) (v*c):=by
 unfold aTy at *
 rw[mul_left_comm,h]
 ring
theorem aTy.sub(h:aTy p q a b c)(k:aTy p q i j l)
  (ha:i≤a)(hb:j≤b)(hc:l≤c):
  aTy p q (a-i) (b-j) (c-l):=by
 unfold aTy at *
 have hp:=Nat.mul_le_mul_left p ha
 have hq:=Nat.mul_le_mul_left q hc
 rw[Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
 omega
theorem aTy.cut(h:aTy p q a b c)(k:aTy p q i j l):
  aTx p q (a-i) (b-j) (c-l):=by
 unfold aTx
 rw[Nat.mul_sub,h,k,Nat.mul_sub,Nat.mul_sub]
 omega
theorem aTx.add(h:aTx p q a b c)(k:aTx p q i j l):
  aTx p q (a+i) (b+j) (c+l):=by
 unfold aTx at *
 rw[Nat.mul_add,Nat.mul_add p,Nat.mul_add q]
 omega
theorem aTx.strict(h:aTx p q a b c)(k:aTy p q i j l)
  (hp:0<p+q)(ha:a< i)(hc:c<l):b<j:=by
 have h₁:=Nat.mul_le_mul_left p ha
 have h₂:=Nat.mul_le_mul_left q hc
 rw[Nat.mul_succ] at h₁ h₂
 refine Nat.lt_of_mul_lt_mul_left (show(p+q)*b<(p+q)*j from ?_)
 unfold aTy at k
 unfold aTx at h
 omega
end aaa.Biv
end
end
/- AsterSecant71 -/
section
/-! The smaller-box column cost is convex under affine change of height. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{L D P Q:ℕ}
theorem aTy.right(h:aTy p q a b c)(d:ℕ):
  aTy p q (a*d) (b*d) (c*d):=by simpa only[mul_comm d] using h.scale d
theorem aTy.aFJ(h:aTy p q i j l)(a w d:ℕ):
  aTx p q (adI.aFJ a w w d i) (adI.aFJ a w w d j)
   (adI.aFJ a w w d l):=by
 simp only[adI.aFJ,aTx,mul_sum,←sum_add_distrib]
 exact sum_le_sum fun x _=>h.cut (aTy.fixed p q (d*x.degree))
def allowed(d L m e:ℕ):=
 d≤178276∧e*(L+178276-d)+L≤m*178276
theorem allowed.mono(h:allowed d L m e)(hi:i≤L):allowed d i m e:=by
 exact⟨h.1,(Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
  (Nat.add_le_add_right hi _) _)) hi).trans h.2⟩
theorem allowed.fee(h:allowed d L m e):e*(L+178276-d)≤m*178276:=
 (Nat.le_add_right _ _).trans h.2
theorem allowed.limit(h:allowed d L m e):L≤adI.ajr d L m e:=by
 have:=h.2
 unfold adI.ajr
 omega
theorem aTy.aEO(h:aTy p q i j l)(g:aTy p q a b c)
  (hi:allowed a i m e)(hj:allowed b j m e)(hl:allowed c l m e):
  aTy p q (adI.ajr a i m e) (adI.ajr b j m e) (adI.ajr c l m e):=by
 have he:=(h.add (aTy.fixed p q 178276)).sub g (hi.1.trans (Nat.le_add_left _ _))
  (hj.1.trans (Nat.le_add_left _ _)) (hl.1.trans (Nat.le_add_left _ _))
 exact(aTy.fixed p q _).sub (he.scale e) hi.fee hj.fee hl.fee
def aTH(d L b u a w m e δ:ℕ):=
 let n:=adI.ajr d L m e
 262144*δ+adI.aFJ (a-b) (w-u) (w-u) d (n-L)+d*aFP a w<n*aHc a w
theorem aTH.sound{δ:ℕ}(h:aTH d L b u a w m e δ):
  adI.aKm d L b u a w m e δ:=
 Nat.lt_of_add_lt_add_right (lt_of_lt_of_le h (aGm a w d _))
theorem interpolate{δ:ℕ}(h₁:aTH d i b u a w m e δ)
  (h₂:aTH d l b u a w m e δ)(h₃:allowed d l m e)(hi:i≤j)(hl:j≤l):
  adI.aKm d j b u a w m e δ:=by
 obtain⟨p,q,hp,hg⟩:=weights hi hl
 have ha:=h₃.mono (hi.trans hl)
 have hb:=h₃.mono hl
 have hx:=hg.aEO (aTy.fixed p q d) ha hb h₃
 have he:=hx.sub hg ha.limit hb.limit h₃.limit
 have hr:=(((aTy.fixed p q (262144*δ)).below.add
  (he.aFJ (a-b) (w-u) d)).add (aTy.fixed p q (d*aFP a w)).below)
 exact aTH.sound (hr.strict (hx.right _) hp h₁ h₂)
end aaa.Biv
end
end
/- AsterGridStep71 -/
section
/-! A certificate for each interval of heights and a recursive finite covering test. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.Biv
open Finset
open scoped Classical
variable{a b c d e f g h i j l m n p q r s t u v w:ℕ}
variable{δ L:ℕ}
def aTA(d L b u a w m e δ:ℕ):=
 let n:=adI.ajr d L m e
 decide (0<d∧w≤a∧w-u≤a-b∧d*(w-u)≤n-L ∧
  262144*δ+aSB (a-b) (w-u) d (n-L)+d*aFQ a w<n*aiJ a w)
theorem aTB(h:aTA d L b u a w m e δ=true):aTH d L b u a w m e δ:=by
 simp only[aTA,decide_eq_true_eq] at h
 obtain⟨hd,ha,ht,hw,he⟩:=h
 unfold aTH
 dsimp only
 rw[aSC hd ht hw,aFR ha,aGo ha]
 exact he
structure Step where
 total:ℕ
 width:ℕ
 depth:ℕ
 step:ℕ
 high:ℕ
 abe:ℕ
def Step.as3(d b u n i:ℕ)(x:Step):=
 let a:=x.total
 let w:=x.width
 let m:=x.depth
 let e:=x.step
 let j:=x.high
 let δ:=x.abe
 decide (d≤178276∧e*(j+178276-d)+j≤ m*178276∧aaq.Below b u (a+b) (w+u) n) &&
  aTA d i b u a w m e δ && aTA d j b u a w m e δ && aTF b u a w m e δ
def ahF(d b u n L:ℕ):=
 ∃a w m e δ,adI.aKn b u a w m e δ∧adI.aKm d L b u a w m e δ ∧
  aaq.Below b u (a+b) (w+u) n
theorem Step.sound{x:Step}(h:x.as3 d b u n i=true)(hi:i≤L)(hl:L≤x.high):
  ahF d b u n L:=by
 simp only[as3,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨⟨⟨hd,he,hb⟩,h₁⟩,h₂⟩,hm⟩:=h
 exact⟨_,_,_,_,_,aTG hm,interpolate (aTB h₁) (aTB h₂) ⟨hd,he⟩ hi hl,hb⟩
def aTI(d b u n:ℕ):ℕ→ List Step→Bool
 | i,[]=>decide ((b+u)*178276< i)
 | i,x::xs=>x.as3 d b u n i && aTI d b u n (x.high+1) xs
theorem aTJ{xs:List Step}(h:aTI d b u n i xs=true)
  (hi:i≤L)(hl:L≤(b+u)*178276):ahF d b u n L:=by
 induction xs generalizing i with
 | nil=>
  rw[aTI,decide_eq_true_eq] at h
  omega
 | cons x xs ih=>
  rw[aTI,Bool.and_eq_true] at h
  by_cases hx:L≤x.high
  · exact x.sound h.1 hi hx
  exact ih h.2 (by omega)
def aTC(d b u n:ℕ)(xs:List Step):=
 decide (aaq.Below b u (251+b) (109+u) n) && aTI d b u n (d*b) xs
theorem aTD{xs:List Step}(h:aTC d b u n xs=true):
  adI.aTf d b u n:=by
 rw[aTC,Bool.and_eq_true] at h
 exact⟨of_decide_eq_true h.1,fun _ hi hl _ _ _=>Or.inl (aTJ h.2 hi hl)⟩
end aaa.Biv
end
end
/- Shared terms of the ordinary and terminal tests. -/
noncomputable section
namespace aaa.aaq
open aeP Raw aae Finset Biv
def aaP(b u:ℕ):ℕ:=(
 if b=15∧u=5 then 13290 else
 if b=18∧u=6 then 16610 else
 if b=17∧u=7 then 18600 else
 if b=18∧u=7 then 17500 else
 if b=19∧u=7 then 15260 else
 if b=16∧u=8 then 14780 else
 if b=17∧u=8 then 16080 else
 if b=18∧u=8 then 14780 else
 if b=8∧u=7 then 22500 else
 if b=9∧u=7 then 16540 else
 if b=13∧u=6 then 22000 else
 if b=14∧u=6 then 19500 else
 if b=10∧u=7 then 22500 else
 if b=17∧u=6 then 23100 else
 if b=11∧u=7 then 19900 else
 if b=12∧u=7 then 19900 else
 if b=14∧u=7 then 19900 else
 if b=15∧u=7 then 21500 else
 if b=16∧u=7 then 19900 else
 if b=3∧u=6 then 14000 else if b=4∧u=6 then 14500 else if b=8∧u=6 then 19500 else
 if b=9∧u=6 then 19500 else if b=10∧u=6 then 19500 else
 if b=5∧u=6 then 13500 else if b=6∧u=6 then 14500 else if b=7∧u=6 then 21000 else
 if b=12∧u=6 then 22320 else if b=11∧u=6 then 19500 else if b=13∧u=7 then 20500 else if b=14∧u=7 then 16600 else if b=11∧u=7 then 16600 else if b=12∧u=7 then 16600 else if b=15∧u=7 then 16600 else if b=16∧u=7 then 16600 else
 if u=5 then (if b≤6 then 5000 else if b≤7 then 7520 else if b≤8 then 8860 else if b≤9 then 8980 else if b≤10 then 10288 else if b≤11 then 11643 else if b≤12 then 12997 else if b≤13 then 14352 else if b≤14 then 15707 else if b≤15 then 11200 else if b≤16 then 11510 else if b≤17 then 11770 else if b≤18 then 11930 else 14500) else
 if u=6 then (if b≤2 then 6400 else if b≤3 then 7600 else if b≤4 then 10360 else if b≤5 then 11100 else if b≤6 then 12380 else if b≤7 then 13780 else if b≤8 then 15880 else if b≤9 then 16220 else if b≤10 then 16710 else if b≤11 then 16980 else if b≤12 then 17710 else if b≤13 then 17080 else if b≤14 then 17180 else if b≤15 then 16800 else if b=16 then 17789 else if b≤17 then 17000 else if b≤18 then 14000 else 11600) else
 if u=7 then (if b≤3 then 10930 else if b≤4 then 14660 else if b≤7 then 14970 else if b≤9 then 15120 else if b≤10 then 12900 else if b≤17 then 15500 else if b≤22 then 11620 else 17600) else
 if u=8 then (if b≤5 then 11560 else if b≤12 then 11710 else if b≤18 then 12010 else if b≤21 then 12310 else 12240) else
 if u=9 then (if b≤5 then 16600 else if b≤10 then 14700 else if b≤11 then 13800 else 12320) else
 (17500))*10000000000000
def middle(b u:ℕ):ℕ:=(
 if u=5 then (if b≤6 then 5000 else if b≤7 then 7520 else if b≤8 then 8860 else if b≤9 then 8980 else if b≤13 then 8000 else if b≤14 then 10880 else if b≤15 then 11200 else if b≤16 then 11510 else if b≤17 then 11770 else if b≤18 then 11880 else 14500) else
 if u=6 then (if b≤2 then 6400 else if b≤3 then 7600 else if b≤4 then 10360 else if b≤5 then 11100 else if b≤6 then 12380 else if b≤7 then 13780 else if b≤8 then 14100 else if b≤9 then 15100 else if b≤10 then 15400 else if b≤11 then 16100 else if b≤12 then 16400 else if b≤13 then 17080 else if b≤14 then 17180 else if b≤15 then 16800 else if b≤17 then 17000 else if b≤18 then 14000 else 11600) else
 if u=7 then (if b≤3 then 10930 else if b≤4 then 14660 else if b≤7 then 14970 else if b≤9 then 15120 else if b≤10 then 12900 else if b≤17 then 15500 else if b≤22 then 11620 else 17600) else
 if u=8 then (if b≤5 then 11560 else if b≤12 then 11710 else if b≤18 then 12010 else if b≤21 then 12310 else 12240) else
 if u=9 then (if b≤5 then 16600 else if b≤10 then 14700 else if b≤11 then 13800 else 12320) else
 (17500))*10000000000000
def narrow(b u:ℕ):=
 (u=5∧2≤b∧b≤19) ∨
 (u=6∧2≤b∧b≤21) ∨
 (u=7∧3≤b∧b≤23) ∨
 (u=8∧3≤b∧b≤24) ∨
 (u=9∧3≤b∧b≤25) ∨
 (u=10∧6≤b∧b≤23)
def core(b u:ℕ):=
 (narrow b u ∨
  (u=5∧b=20)∨(u=6∧b=22)∨(u=7∧b=24) ∨
  (u=8∧25≤b∧b≤27)∨(u=9∧26≤b∧b≤29) ∨
  (u=10∧(b=4∨b=5∨24≤b∧b≤35)) ∨
  (u=11∧4≤b∧b≤31)∨(u=12∧12≤b∧b≤26))∧(u=5→15≤b)
end aaa.aaq
end
/- AsterAlternatives71 -/
section
/-! After the arithmetic surplus checks a physical ordinary or terminal factor must exist. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.adI
open MvPolynomial Finset Module abk.Geometry abk.agR abk.asb
open aeP Raw aae
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:ahI k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
variable{E:Type} [Field E][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)
open ProximityPrize.Benchmark abk.Protocol
variable{fam:Family}{ρ:K →+* k}{z:K}
variable[CharP k 2130706433][CharP E 2130706433][Infinite E]
open aaq
local notation "jets" => ajD E ρ fam
structure aTz(fam:Family) (y:K→ Coord→E) (R H:ahI k):Prop
  extends Rich fam y R H (aaP H.totalDegree (Raw.index H)) where
 band:core H.totalDegree (Raw.index H)
 mixed:Raw.index H=5→aPC E H
 high:slice H.totalDegree (Raw.index H) (251+H.totalDegree) (109+Raw.index H) <
  aaP H.totalDegree (Raw.index H)
end aaa.adI
end
end
