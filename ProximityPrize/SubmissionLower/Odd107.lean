import ProximityPrize.SubmissionLower.OddSamples107
set_option linter.all false

set_option Elab.async false

private theorem Dp{p:Prop}(h:p:=by decide):p:=h
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
/- Height 952. Quadratic degree eleven. -/
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 36000
set_option linter.all false
noncomputable section
namespace Aster71.Odd
namespace Basis
open Polynomial Finset
open scoped Classical
def due(m j:ℕ):=max (min m 8-2-j) ((2*min m 8-2*j)/3)
def lowRate:Rate:=⟨0,100000,100000,400000,
 fun i=>([0,64767000000,122594973808,189213600000,259070561796,321268716760,379986061628,442877259828][i]?).getD 0,
 fun j i=>((if j=3 then [0,64767000000,129534000000,194301000000,259068000000,323835000000,388602000000,453369000000] else if j=4 then [0,64767000000,129534000000,194301000000,259070561796,323837561796,388604561796,453371561796] else [0,64767000000,129534000000,194301000000,259068000000,323835000000,388602000000,453369000000])[i]?).getD 0,
 453371561796⟩
def lowRateRows:List Row:=[
  ⟨0,0,300000⟩,
  ⟨333333,133333,1⟩,
  ⟨480000,80000,0⟩,
  ⟨642858,57142,6⟩,
  ⟨777780,44444,4⟩,
  ⟨900007,36363,7⟩,
  ⟨1038465,30769,3⟩]
theorem lowRatePaid:Paid lowRate 7 178295 132023:=
 checked (rows:=lowRateRows) (by decide+kernel)
theorem lowRateCover:Covers due lowRate 300000 8 2000000:=by
 intro m i j r a q p hi hj hr
 unfold due at hi hj hr
 change 2000000≤0*(2*q+j)+100000*(a+i)+100000*(3*p+2*r)+300000*(8-m)
 omega
def shortRate:Rate:=⟨0,162000,69000,423360,
 fun i=>([0,64767000000,120568951680,177387750000,241107052800,302344700160,361680447000,422193939284,479987415552][i]?).getD 0,
 fun j i=>((if j=3 then [0,64767000000,129534000000,194301000000,259068000000,323835000000,388602000000,453369000000,518136000000] else if j=4 then [0,64767000000,129534000000,194301000000,259068000000,323835000000,388602000000,453369000000,518136000000] else [0,64767000000,129534000000,194301000000,259068000000,323835000000,388602000000,453369000000,518136000000])[i]?).getD 0,
 518136000000⟩
def shortRateRows:List Row:=[
  ⟨0,0,300000⟩,
  ⟨317760,141120,0⟩,
  ⟨450000,75000,0⟩,
  ⟨554160,60480,0⟩,
  ⟨679440,47040,0⟩,
  ⟨813000,37500,0⟩,
  ⟨921548,32566,0⟩,
  ⟨1034832,28224,0⟩]
theorem shortRatePaid:Paid shortRate 8 178295 132023:=
 checked (rows:=shortRateRows) (by decide+kernel)
theorem shortRateCover:Covers due shortRate 300000 8 1938000:=by
 intro m i j r a q p hi hj hr
 unfold due at hi hj hr
 change 1938000≤0*(2*q+j)+162000*(a+i)+69000*(3*p+2*r)+300000*(8-m)
 omega
def pairRate:Rate:=⟨0,74700,112650,490500,
 fun i=>([0,64767000000,118258500000,191207356200,259076314098,322184043200,384580193900,444067211400,512982806400][i]?).getD 0,
 fun j i=>((if j=3 then [0,64767000000,129534000000,194301000000,259068000000,323835000000,388602000000,453369000000,518136000000] else if j=4 then [0,64767000000,129534000000,194301000000,259076314098,323843314098,388610314098,453377314098,518152628196] else [0,64767000000,129534000000,194301000000,259068000000,323835000000,388602000000,453369000000,518136000000])[i]?).getD 0,
 518168124000⟩
def pairRateRows:List Row:=[
  ⟨0,0,300000⟩,
  ⟨300000,150000,0⟩,
  ⟨432900,98100,0⟩,
  ⟨564729,70071,3⟩,
  ⟨725300,50000,0⟩,
  ⟨899600,37550,0⟩,
  ⟨900600,37500,0⟩,
  ⟨1110600,30000,0⟩]
theorem pairRatePaid:Paid pairRate 8 178295 132023:=
 checked (rows:=pairRateRows) (by decide+kernel)
theorem pairRateCover:Covers due pairRate 300000 8 2025300:=by
 intro m i j r a q p hi hj hr
 unfold due at hi hj hr
 change 2025300≤0*(2*q+j)+74700*(a+i)+112650*(3*p+2*r)+300000*(8-m)
 omega
end Basis
end Aster71.Odd
end
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000
set_option linter.all false
noncomputable section
namespace Aster71.Odd.Basis
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{d n:ℕ}{F G P Q:k[X][X]}{α β:k}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
def PaidJets(pin msg:ι→k)(μ:ι→ℕ)(F:k[X][X]):=
 ∀i j,j≤8→(Polynomial.X-C (pin i))^(due (μ i) j)∣(taylor (C (msg i)) F).coeff j
theorem qlower(hf:F≠0)(hr:F.natDegree≤8)(hv:PaidJets pin msg μ F)(i:ι):
  7≤tag (pin i) (msg i) 2 1 F+(8-μ i):=by
 obtain⟨j,hj,he⟩:=tag_best (pin i) (msg i) 2 1 hf
 have hh:=(le_rootMultiplicity_iff hj).mpr (hv i j
  ((le_natDegree_of_ne_zero hj).trans (by rwa[natDegree_taylor])))
 unfold due at hh
 omega
theorem qleading(α β:k)(hf:F≠0):
  tag α β 2 1 F≤2*rootMultiplicity α F.leadingCoeff+F.natDegree:=by
 have hl:(taylor (C β) F).coeff F.natDegree≠0:=by
  rw[coeff_taylor_natDegree]
  exact leadingCoeff_ne_zero.mpr hf
 simpa only[coeff_taylor_natDegree,one_mul] using tag_upper α 2 1 hl
theorem triple(g:Samples pin msg d 178295)(hd:131672≤d)
  (hp:Irreducible P)(hl:P.natDegree=1)(hg:G≠0)(ht:G.natDegree=5)
  (hv:PaidJets pin msg μ (P*(P*(P*G))))(hm:height d (P*(P*(P*G)))+d*3≤n):
  1493725≤(∑i,(8-μ i))+n:=by
 have he:(P*(P*(P*G))).natDegree=8:=by
  simp only[natDegree_mul hp.ne_zero hg,natDegree_mul hp.ne_zero (mul_ne_zero hp.ne_zero hg),
   natDegree_mul hp.ne_zero (mul_ne_zero hp.ne_zero (mul_ne_zero hp.ne_zero hg)),hl,ht]
 have hj:=qlower (mul_ne_zero hp.ne_zero (mul_ne_zero hp.ne_zero (mul_ne_zero hp.ne_zero hg))) he.le hv
 have hx (i:ι):2≤(8-μ i)+2*full 0 P (pin i) (msg i) +
   2*rootMultiplicity (pin i) G.leadingCoeff:=by
  have hh:=hj i
  rw[tag_mul _ _ _ _ hp.ne_zero (mul_ne_zero hp.ne_zero (mul_ne_zero hp.ne_zero hg)),
    tag_mul _ _ _ _ hp.ne_zero (mul_ne_zero hp.ne_zero hg),tag_mul _ _ _ _ hp.ne_zero hg] at hh
  have ht':=tag_bound (pin i) (msg i) 2 1 (hp.isPrimitive (by omega))
  have hv':=qleading (pin i) (msg i) hg
  unfold full
  split<;>omega
 have hs:=sum_le_sum (s:=univ) fun i _=>hx i
 simp only[sum_const,card_univ,g.size,smul_eq_mul,sum_add_distrib,←mul_sum] at hs
 have ht':=height_floor d hp.ne_zero
 rw[hl] at ht'
 have hp':=pencil_bound (n:=0) g hl (by simp) (Nat.add_sub_of_le ht').symm
 have hh:=g.roots G.leadingCoeff (fun i=>rootMultiplicity (pin i) G.leadingCoeff)
  (leadingCoeff_ne_zero.mpr hg) (fun i=>pow_rootMultiplicity_dvd _ _)
 have hc:G.leadingCoeff.natDegree+d*G.natDegree≤height d G:=
  height_lower (i:=G.natDegree) (leadingCoeff_ne_zero.mpr hg) d
 rw[height_mul d hp.ne_zero (mul_ne_zero hp.ne_zero (mul_ne_zero hp.ne_zero hg)),
   height_mul d hp.ne_zero (mul_ne_zero hp.ne_zero hg),height_mul d hp.ne_zero hg] at hm
 rw[ht] at hc
 clear * - ht ht' hp' hm hs hh hc hd
 omega
end Aster71.Odd.Basis
end
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 32000
set_option linter.all false
noncomputable section
namespace Aster71.Odd.Basis
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k][CharP k 2130706433]
variable{d n:ℕ}{F G P Q:k[X][X]}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
variable{w:Rate}{S B:ℕ}
theorem singleEntry(g:Samples pin msg d 178295)(hd:d≤132023)
  (hw:Paid w 8 178295 132023)
  (hf:F≠0)(hr:F.natDegree≤8)
  (h:∀Q:k[X][X],Irreducible Q→Q∣F→0<Q.natDegree →
   w.one Q.natDegree≤B*Q.natDegree):
  Entry pin msg d w F (B*F.natDegree):=by
 induction F using WfDvdMonoid.induction_on_irreducible with
 | zero=>contradiction
 | unit u hu=>exact entry_zero g hw hf (natDegree_eq_zero_of_isUnit hu) _
 | mul G P hg hp ih=>
  rw[natDegree_mul hp.ne_zero hg] at hr ⊢
  have ih':=ih hg (by omega) (fun Q hq hi=>h Q hq (dvd_mul_of_dvd_right hi _))
  by_cases he:P.natDegree=0
  · exact Entry.mul hp.ne_zero hg (entry_zero g hw hp.ne_zero he 0) ih'
     (by rw[he,zero_add,zero_add])
  have ht:=regular_prime hp (by omega) (by omega)
  exact Entry.mul hp.ne_zero hg (entry_regular g hd hw ht (by omega) (by omega)) ih'
   (by rw[Nat.mul_add];exact Nat.add_le_add (h P hp (dvd_mul_right ..) (by omega)) le_rfl)
theorem uniformPair(i:ℕ)(h:i≤8):pairRate.one i≤64770000000*i:=by
 interval_cases i<;>decide
theorem uniformShort(i:ℕ)(h:i≤8)(h1:i≠1):
  shortRate.one i≤60469000000*i:=by
 interval_cases i<;>first | decide | contradiction
def few(G:k[X][X]):= ∀P:k[X][X],Irreducible P→ P∣G→ P.natDegree≠1
theorem shortEntry(g:Samples pin msg d 178295)(hd:d≤132023)
  (hf:F≠0)(hr:F.natDegree≤8)(h:few F):
  Entry pin msg d shortRate F (60469000000*F.natDegree):=by
 apply singleEntry g hd shortRatePaid hf hr
 intro Q hq hi _
 exact uniformShort _ ((natDegree_le_of_dvd hi hf).trans hr) (h Q hq hi)
theorem dual(g:Samples pin msg d 178295)(hf:F≠0)(he:F.natDegree=8)
  (hv:PaidJets pin msg μ F)(hc:Covers due w 300000 8 S)
  (h:Entry pin msg d w F B)(hm:height d F+d*3≤n):
  262144*S+w.tax*(d*11)≤B+w.tax*n+300000*∑i,(8-μ i):=by
 have ha:=sum_le_sum fun i (_:i∈univ)=>paid_at hf he.le hc (hv i)
 simp only[sum_const,card_univ,g.size,smul_eq_mul,sum_add_distrib,←mul_sum] at ha
 unfold Entry at h
 rw[he] at h
 have hx:=Nat.mul_le_mul_left w.tax hm
 rw[Nat.mul_add] at hx
 rw[show 11=8+3 by decide,Nat.mul_add d,Nat.mul_add w.tax]
 omega
theorem viaShort(g:Samples pin msg d 178295)(lo:131672≤d)
  (hf:F≠0)(he:F.natDegree=8)(hv:PaidJets pin msg μ F)
  (hm:height d F+d*3≤n)(h:Entry pin msg d shortRate F 488050000000):
  1493725≤(∑i,(8-μ i))+n:=by
 have h':=dual g hf he hv shortRateCover h hm
 change 508035072000+423360*(d*11)≤488050000000+423360*n+300000*∑i,(8-μ i) at h'
 clear * - lo h'
 omega
theorem viaPair(g:Samples pin msg d 178295)(hd:d≤132023)(lo:131672≤d)
  (hp:Regular P)(hl:P.natDegree=2)(hg:G≠0)(he:(P*G).natDegree=8)
  (hv:PaidJets pin msg μ (P*G))(hm:height d (P*G)+d*3≤n):
  1493725≤(∑i,(8-μ i))+n:=by
 have hn:=hp.1.ne_zero
 have hh:G.natDegree=6:=by rw[natDegree_mul hn hg,hl] at he;omega
 have ha:=singleEntry (B:=64770000000) g hd pairRatePaid hg (by omega)
  (fun Q _ hi _=>uniformPair _ ((natDegree_le_of_dvd hi hg).trans (by omega)))
 have hb:=entry_regular g hd pairRatePaid hp (by omega) (by omega)
 rw[hl] at hb
 rw[hh] at ha
 have h:=Entry.mul hn hg hb ha (by decide:pairRate.one 2+64770000000*6≤506880000000)
 have h':=dual g (mul_ne_zero hn hg) he hv pairRateCover h hm
 change 530920243200+490500*(d*11)≤506880000000+490500*n+300000*∑i,(8-μ i) at h'
 clear * - lo h'
 omega
end Aster71.Odd.Basis
end
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option linter.all false
noncomputable section
namespace Aster71.Odd.Basis
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k][CharP k 2130706433]
variable{d n:ℕ}{F G P Q:k[X][X]}
variable{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}
theorem linearPair(hp:Irreducible P)(hq:Irreducible Q)
  (hl:P.natDegree=1)(hk:Q.natDegree=1)(hn:¬P∣Q):Regular (P*Q):=by
 obtain⟨hp₁,hp₂⟩:=regular_prime hp (by omega) (by omega)
 obtain⟨hq₁,hq₂⟩:=regular_prime hq (by omega) (by omega)
 refine⟨hp₁.mul hq₁,?_⟩
 rw[Polynomial.map_mul]
 have he:=base_irreducible hp (by omega)
 apply hp₂.mul hq₂
 exact he.coprime_iff_not_dvd.mpr fun h=>hn
  (hp₁.dvd_of_fraction_map_dvd_fraction_map (K:=FractionRing k[X]) h)
theorem positiveFactor(hg:G≠0)(ht:0<G.natDegree):
  ∃Q:k[X][X],Irreducible Q∧Q∣G∧0<Q.natDegree:=by
 induction G using WfDvdMonoid.induction_on_irreducible with
 | zero=>contradiction
 | unit u hu=>rw[natDegree_eq_zero_of_isUnit hu] at ht;omega
 | mul G Q hn hq ih=>
  by_cases hh:0<Q.natDegree
  · exact⟨Q,hq,dvd_mul_right ..,hh⟩
  rw[natDegree_mul hq.ne_zero hn] at ht
  obtain⟨P,hp,hv,ht'⟩:=ih hn (by omega)
  exact⟨P,hp,dvd_mul_of_dvd_right hv _,ht'⟩
theorem onlyOne(g:Samples pin msg d 178295)(hd:d≤132023)
  (hp:Irreducible P)(hl:P.natDegree=1)(hg:G≠0)(he:G.natDegree=7)(h:few G):
  Entry pin msg d shortRate (P*G) 488050000000:=by
 have ha:=shortEntry g hd hg (by omega) h
 have hb:=entry_regular g hd shortRatePaid (regular_prime hp (by omega) (by omega))
  (by omega) (by omega)
 rw[hl] at hb
 rw[he] at ha
 exact Entry.mul hp.ne_zero hg hb ha Dp
theorem twiceAndRest(g:Samples pin msg d 178295)(hd:d≤132023)
  (hp:Irreducible P)(hl:P.natDegree=1)(hg:G≠0)(he:G.natDegree=6)(h:few G):
  Entry pin msg d shortRate (P*(P*G)) 488050000000:=by
 obtain⟨Q,hq,hdiv,hu⟩:=positiveFactor hg (by omega)
 have hk:=h Q hq hdiv
 obtain⟨U,rfl⟩:=hdiv
 have hn:=right_ne_zero_of_mul hg
 rw[natDegree_mul hq.ne_zero hn] at he
 have hu':few U:=fun R hr hi=>h R hr (dvd_mul_of_dvd_right hi _)
 have hu'':=regular_pair hp hq (by omega) hu (by omega) (by omega)
 have ha:=shortEntry g hd hn (by omega) hu'
 have hb:Entry pin msg d shortRate (P*Q) (shortRate.one (P*Q).natDegree):=
  entry_regular g hd shortRatePaid hu'' (by rw[natDegree_mul hp.ne_zero hq.ne_zero];omega)
   (by rw[natDegree_mul hp.ne_zero hq.ne_zero];omega)
 have ht:=Entry.mul (mul_ne_zero hp.ne_zero hq.ne_zero) hn hb ha
  (show shortRate.one (P*Q).natDegree+60469000000*U.natDegree≤60469000000*7 by
   have hh:=uniformShort (P*Q).natDegree (by rw[natDegree_mul hp.ne_zero hq.ne_zero];omega)
    (by rw[natDegree_mul hp.ne_zero hq.ne_zero];omega)
   rw[natDegree_mul hp.ne_zero hq.ne_zero] at hh ⊢
   omega)
 rw[mul_assoc] at ht
 have hv:=entry_regular g hd shortRatePaid (regular_prime hp (by omega) (by omega))
  (by omega) (by omega)
 rw[hl] at hv
 exact Entry.mul hp.ne_zero (mul_ne_zero hp.ne_zero hg) hv ht Dp
theorem contact(g:Samples pin msg d 178295)(hd:d≤132023)(lo:131672≤d)
  (hf:F≠0)(hr:F.natDegree≤8)(hv:PaidJets pin msg μ F)
  (hm:height d F+d*3≤n):
  1493725≤(∑i,(8-μ i))+n:=by
 by_cases hr':F.natDegree≤7
 · have ha:=barrier g hd lowRatePaid hf hr' lowRateCover (fun i j hj=>hv i j (by omega)) hm
   change 524288000000+400000*(d*10)≤453371561796+400000*n+300000*∑i,(8-μ i) at ha
   clear * - lo ha
   omega
 have he:F.natDegree=8:=by omega
 by_cases h0:few F
 · have ha:=shortEntry g hd hf hr h0
   rw[he] at ha
   apply viaShort g lo hf he hv hm
   exact le_trans ha (Nat.add_le_add (by decide:60469000000*8≤488050000000) le_rfl)
 unfold few at h0
 push Not at h0
 obtain⟨P,hp,⟨G,rfl⟩,hl⟩:=h0
 have hg:=right_ne_zero_of_mul hf
 have h7:G.natDegree=7:=by rw[natDegree_mul hp.ne_zero hg,hl] at he;omega
 by_cases h1:few G
 · exact viaShort g lo hf he hv hm (onlyOne g hd hp hl hg h7 h1)
 unfold few at h1
 push Not at h1
 obtain⟨Q,hq,hdiv,hk⟩:=h1
 by_cases hpd:P∣Q
 case neg=>
  obtain⟨U,rfl⟩:=hdiv
  rw[←mul_assoc] at hf he hv hm
  exact viaPair g hd lo (linearPair hp hq hl hk hpd)
   (by rw[natDegree_mul hp.ne_zero hq.ne_zero,hl,hk]) (right_ne_zero_of_mul hf) he hv hm
 obtain⟨V,rfl⟩:=hpd.trans hdiv
 have hn:=right_ne_zero_of_mul hg
 have h6:V.natDegree=6:=by rw[natDegree_mul hp.ne_zero hn,hl] at h7;omega
 by_cases h2:few V
 · exact viaShort g lo hf he hv hm (twiceAndRest g hd hp hl hn h6 h2)
 unfold few at h2
 push Not at h2
 obtain⟨R,hR,hdivR,hlR⟩:=h2
 by_cases hpdR:P∣R
 · obtain⟨U,rfl⟩:=hpdR.trans hdivR
   have hu:=right_ne_zero_of_mul hn
   apply triple g lo hp hl hu _ hv hm
   rw[natDegree_mul hp.ne_zero hu,hl] at h6
   omega
 obtain⟨U,rfl⟩:=hdivR
 rw[show P*(P*(R*U))=(P*R)*(P*U) by ring] at hf he hv hm
 exact viaPair g hd lo (linearPair hp hR hl hlR hpdR)
  (by rw[natDegree_mul hp.ne_zero hR.ne_zero,hl,hlR]) (right_ne_zero_of_mul hf) he hv hm
end Aster71.Odd.Basis
end
set_option Elab.async false
set_option linter.all false
section
set_option linter.all false
section SlopeRows
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
namespace Basis8
set_option Elab.async false
def joint(H:Form k):Form k:=
 6*pd 0 (pd 1 (pd 2 (pd 3 H))) +
 pd 1 (pd 1 (pd 2 (pd 2 H))) +
 pd 1 (pd 1 (pd 1 (pd 3 H)))
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
private theorem flip10(F:Form k):pd 1 (pd 0 F)=pd 0 (pd 1 F):=pderiv_comm _ _ _
private theorem flip20(F:Form k):pd 2 (pd 0 F)=pd 0 (pd 2 F):=pderiv_comm _ _ _
private theorem flip21(F:Form k):pd 2 (pd 1 F)=pd 1 (pd 2 F):=pderiv_comm _ _ _
private theorem flip30(F:Form k):pd 3 (pd 0 F)=pd 0 (pd 3 F):=pderiv_comm _ _ _
private theorem flip31(F:Form k):pd 3 (pd 1 F)=pd 1 (pd 3 F):=pderiv_comm _ _ _
private theorem flip32(F:Form k):pd 3 (pd 2 F)=pd 2 (pd 3 F):=pderiv_comm _ _ _
private theorem die1111111(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 hi)))))) Dp)
private theorem die111112(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 2 hi))))) Dp)
private theorem die11113(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 1 (pd 3 H)))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 1 (index_lo 3 hi)))) Dp)
private theorem die11122(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 1 (pd 2 (pd 2 H)))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 1 (index_lo 2 (index_lo 2 hi)))) Dp)
private theorem die1123(hi:Raw.index H≤6):(pd 1 (pd 1 (pd 2 (pd 3 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 1 (index_lo 2 (index_lo 3 hi))) Dp)
private theorem die1222(hi:Raw.index H≤6):(pd 1 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) Dp)
private theorem die133(hi:Raw.index H≤6):(pd 1 (pd 3 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) Dp)
private theorem die2222(hi:Raw.index H≤6):(pd 2 (pd 2 (pd 2 (pd 2 H))))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 2 (index_lo 2 hi))) Dp)
private theorem die223(hi:Raw.index H≤6):(pd 2 (pd 2 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 2 (index_lo 3 hi)) Dp)
private theorem die233(hi:Raw.index H≤6):(pd 2 (pd 3 (pd 3 H)))=0:=
 gone (lt_of_le_of_lt (index_lo 3 (index_lo 3 hi)) Dp)
private theorem expand0(hi:Raw.index H≤6):
  (pd 0 (T H)) =
  (1)*T (pd 1 H) +
  (1)*z^1*T (pd 0 H):=by
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand1(hi:Raw.index H≤6):
  (pd 1 (T H)) =
  (-2)*T (pd 2 H) +
  (1)*z^2*T (pd 0 H):=by
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand2(hi:Raw.index H≤6):
  (pd 2 (T H)) =
  (6)*T (pd 3 H) +
  (1)*z^3*T (pd 0 H):=by
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand3(hi:Raw.index H≤6):
  (pd 3 (T H)) =
  (1)*z^4*T (pd 0 H):=by
 simp only[jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand00(hi:Raw.index H≤6):
  (pd 0 (pd 0 (T H))) =
  (1)*T (pd 1 (pd 1 H)) +
  (2)*z^1*T (pd 0 (pd 1 H)) +
  (1)*z^2*T (pd 0 (pd 0 H)):=by
 rw[expand0 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand01(hi:Raw.index H≤6):
  (pd 0 (pd 1 (T H))) =
  (-2)*T (pd 1 (pd 2 H)) +
  (-2)*z^1*T (pd 0 (pd 2 H)) +
  (1)*z^2*T (pd 0 (pd 1 H)) +
  (1)*z^3*T (pd 0 (pd 0 H)):=by
 rw[expand1 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand02(hi:Raw.index H≤6):
  (pd 0 (pd 2 (T H))) =
  (6)*T (pd 1 (pd 3 H)) +
  (6)*z^1*T (pd 0 (pd 3 H)) +
  (1)*z^3*T (pd 0 (pd 1 H)) +
  (1)*z^4*T (pd 0 (pd 0 H)):=by
 rw[expand2 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand03(hi:Raw.index H≤6):
  (pd 0 (pd 3 (T H))) =
  (1)*z^4*T (pd 0 (pd 1 H)) +
  (1)*z^5*T (pd 0 (pd 0 H)):=by
 rw[expand3 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand11(hi:Raw.index H≤6):
  (pd 1 (pd 1 (T H))) =
  (4)*T (pd 2 (pd 2 H)) +
  (-4)*z^2*T (pd 0 (pd 2 H)) +
  (1)*z^4*T (pd 0 (pd 0 H)):=by
 rw[expand1 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand12(hi:Raw.index H≤6):
  (pd 1 (pd 2 (T H))) =
  (-12)*T (pd 2 (pd 3 H)) +
  (6)*z^2*T (pd 0 (pd 3 H)) +
  (-2)*z^3*T (pd 0 (pd 2 H)) +
  (1)*z^5*T (pd 0 (pd 0 H)):=by
 rw[expand2 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand13(hi:Raw.index H≤6):
  (pd 1 (pd 3 (T H))) =
  (-2)*z^4*T (pd 0 (pd 2 H)) +
  (1)*z^6*T (pd 0 (pd 0 H)):=by
 rw[expand3 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand22(hi:Raw.index H≤6):
  (pd 2 (pd 2 (T H))) =
  (36)*T (pd 3 (pd 3 H)) +
  (12)*z^3*T (pd 0 (pd 3 H)) +
  (1)*z^6*T (pd 0 (pd 0 H)):=by
 rw[expand2 α β hi]
 simp only[jet2,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand000(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (T H)))) =
  (1)*T (pd 1 (pd 1 (pd 1 H))) +
  (3)*z^1*T (pd 0 (pd 1 (pd 1 H))) +
  (3)*z^2*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^3*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand00 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand001(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 1 (T H)))) =
  (-2)*T (pd 1 (pd 1 (pd 2 H))) +
  (-4)*z^1*T (pd 0 (pd 1 (pd 2 H))) +
  (1)*z^2*T (pd 0 (pd 1 (pd 1 H))) +
  (-2)*z^2*T (pd 0 (pd 0 (pd 2 H))) +
  (2)*z^3*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand01 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand002(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 2 (T H)))) =
  (6)*T (pd 1 (pd 1 (pd 3 H))) +
  (12)*z^1*T (pd 0 (pd 1 (pd 3 H))) +
  (1)*z^3*T (pd 0 (pd 1 (pd 1 H))) +
  (6)*z^2*T (pd 0 (pd 0 (pd 3 H))) +
  (2)*z^4*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand02 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand003(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 3 (T H)))) =
  (1)*z^4*T (pd 0 (pd 1 (pd 1 H))) +
  (2)*z^5*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand03 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand011(hi:Raw.index H≤6):
  (pd 0 (pd 1 (pd 1 (T H)))) =
  (4)*T (pd 1 (pd 2 (pd 2 H))) +
  (4)*z^1*T (pd 0 (pd 2 (pd 2 H))) +
  (-4)*z^2*T (pd 0 (pd 1 (pd 2 H))) +
  (-4)*z^3*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand11 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand012(hi:Raw.index H≤6):
  (pd 0 (pd 1 (pd 2 (T H)))) =
  (-12)*T (pd 1 (pd 2 (pd 3 H))) +
  (-12)*z^1*T (pd 0 (pd 2 (pd 3 H))) +
  (6)*z^2*T (pd 0 (pd 1 (pd 3 H))) +
  (-2)*z^3*T (pd 0 (pd 1 (pd 2 H))) +
  (6)*z^3*T (pd 0 (pd 0 (pd 3 H))) +
  (-2)*z^4*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand12 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand013(hi:Raw.index H≤6):
  (pd 0 (pd 1 (pd 3 (T H)))) =
  (-2)*z^4*T (pd 0 (pd 1 (pd 2 H))) +
  (-2)*z^5*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand13 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand022(hi:Raw.index H≤6):
  (pd 0 (pd 2 (pd 2 (T H)))) =
  (36)*z^1*T (pd 0 (pd 3 (pd 3 H))) +
  (12)*z^3*T (pd 0 (pd 1 (pd 3 H))) +
  (12)*z^4*T (pd 0 (pd 0 (pd 3 H))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 H))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand22 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die133 hi]
 all_goals ring1
private theorem expand111(hi:Raw.index H≤6):
  (pd 1 (pd 1 (pd 1 (T H)))) =
  (-8)*T (pd 2 (pd 2 (pd 2 H))) +
  (12)*z^2*T (pd 0 (pd 2 (pd 2 H))) +
  (-6)*z^4*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand11 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand112(hi:Raw.index H≤6):
  (pd 1 (pd 1 (pd 2 (T H)))) =
  (-24)*z^2*T (pd 0 (pd 2 (pd 3 H))) +
  (4)*z^3*T (pd 0 (pd 2 (pd 2 H))) +
  (6)*z^4*T (pd 0 (pd 0 (pd 3 H))) +
  (-4)*z^5*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand12 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die223 hi]
 all_goals ring1
private theorem expand113(hi:Raw.index H≤6):
  (pd 1 (pd 1 (pd 3 (T H)))) =
  (4)*z^4*T (pd 0 (pd 2 (pd 2 H))) +
  (-4)*z^6*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand13 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand122(hi:Raw.index H≤6):
  (pd 1 (pd 2 (pd 2 (T H)))) =
  (36)*z^2*T (pd 0 (pd 3 (pd 3 H))) +
  (-24)*z^3*T (pd 0 (pd 2 (pd 3 H))) +
  (12)*z^5*T (pd 0 (pd 0 (pd 3 H))) +
  (-2)*z^6*T (pd 0 (pd 0 (pd 2 H))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 H))):=by
 rw[expand22 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die233 hi]
 all_goals ring1
private theorem expand0000(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (T H))))) =
  (1)*T (pd 1 (pd 1 (pd 1 (pd 1 H)))) +
  (4)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 H)))) +
  (6)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (4)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand000 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand0001(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 1 (T H))))) =
  (-2)*T (pd 1 (pd 1 (pd 1 (pd 2 H)))) +
  (-6)*z^1*T (pd 0 (pd 1 (pd 1 (pd 2 H)))) +
  (1)*z^2*T (pd 0 (pd 1 (pd 1 (pd 1 H)))) +
  (-6)*z^2*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (3)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (-2)*z^3*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (3)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand001 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand0002(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 2 (T H))))) =
  (6)*T (pd 1 (pd 1 (pd 1 (pd 3 H)))) +
  (18)*z^1*T (pd 0 (pd 1 (pd 1 (pd 3 H)))) +
  (1)*z^3*T (pd 0 (pd 1 (pd 1 (pd 1 H)))) +
  (18)*z^2*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
  (3)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (6)*z^3*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (3)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand002 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand0003(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 3 (T H))))) =
  (1)*z^4*T (pd 0 (pd 1 (pd 1 (pd 1 H)))) +
  (3)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (3)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand003 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand0011(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 1 (pd 1 (T H))))) =
  (4)*T (pd 1 (pd 1 (pd 2 (pd 2 H)))) +
  (8)*z^1*T (pd 0 (pd 1 (pd 2 (pd 2 H)))) +
  (-4)*z^2*T (pd 0 (pd 1 (pd 1 (pd 2 H)))) +
  (4)*z^2*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (-8)*z^3*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (-4)*z^4*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (2)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand011 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand0012(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 1 (pd 2 (T H))))) =
  (-24)*z^1*T (pd 0 (pd 1 (pd 2 (pd 3 H)))) +
  (6)*z^2*T (pd 0 (pd 1 (pd 1 (pd 3 H)))) +
  (-2)*z^3*T (pd 0 (pd 1 (pd 1 (pd 2 H)))) +
  (-12)*z^2*T (pd 0 (pd 0 (pd 2 (pd 3 H)))) +
  (12)*z^3*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
  (-4)*z^4*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (6)*z^4*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (-2)*z^5*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (2)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand012 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
 all_goals ring1
private theorem expand0013(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 1 (pd 3 (T H))))) =
  (-2)*z^4*T (pd 0 (pd 1 (pd 1 (pd 2 H)))) +
  (-4)*z^5*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (-2)*z^6*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (2)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand013 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand0022(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 2 (pd 2 (T H))))) =
  (12)*z^3*T (pd 0 (pd 1 (pd 1 (pd 3 H)))) +
  (36)*z^2*T (pd 0 (pd 0 (pd 3 (pd 3 H)))) +
  (24)*z^4*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (12)*z^5*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (2)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand022 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die133 hi]
 all_goals ring1
private theorem expand0111(hi:Raw.index H≤6):
  (pd 0 (pd 1 (pd 1 (pd 1 (T H))))) =
  (-8)*z^1*T (pd 0 (pd 2 (pd 2 (pd 2 H)))) +
  (12)*z^2*T (pd 0 (pd 1 (pd 2 (pd 2 H)))) +
  (12)*z^3*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (-6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (-6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem expand0112(hi:Raw.index H≤6):
  (pd 0 (pd 1 (pd 1 (pd 2 (T H))))) =
  (-24)*z^2*T (pd 0 (pd 1 (pd 2 (pd 3 H)))) +
  (4)*z^3*T (pd 0 (pd 1 (pd 2 (pd 2 H)))) +
  (-24)*z^3*T (pd 0 (pd 0 (pd 2 (pd 3 H)))) +
  (4)*z^4*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
  (-4)*z^5*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (-4)*z^6*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand112 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand0113(hi:Raw.index H≤6):
  (pd 0 (pd 1 (pd 1 (pd 3 (T H))))) =
  (4)*z^4*T (pd 0 (pd 1 (pd 2 (pd 2 H)))) +
  (4)*z^5*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (-4)*z^6*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (-4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand113 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand0122(hi:Raw.index H≤6):
  (pd 0 (pd 1 (pd 2 (pd 2 (T H))))) =
  (-24)*z^3*T (pd 0 (pd 1 (pd 2 (pd 3 H)))) +
  (36)*z^3*T (pd 0 (pd 0 (pd 3 (pd 3 H)))) +
  (-24)*z^4*T (pd 0 (pd 0 (pd 2 (pd 3 H)))) +
  (12)*z^5*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
  (-2)*z^6*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (12)*z^6*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (-2)*z^7*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand122 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die133 hi]
 all_goals ring1
private theorem expand1111(hi:Raw.index H≤6):
  (pd 1 (pd 1 (pd 1 (pd 1 (T H))))) =
  (-32)*z^2*T (pd 0 (pd 2 (pd 2 (pd 2 H)))) +
  (24)*z^4*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (-8)*z^6*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand111 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die2222 hi]
 all_goals ring1
private theorem expand1112(hi:Raw.index H≤6):
  (pd 1 (pd 1 (pd 1 (pd 2 (T H))))) =
  (-8)*z^3*T (pd 0 (pd 2 (pd 2 (pd 2 H)))) +
  (-36)*z^4*T (pd 0 (pd 0 (pd 2 (pd 3 H)))) +
  (12)*z^5*T (pd 0 (pd 0 (pd 2 (pd 2 H)))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (-6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 H)))):=by
 rw[expand112 α β hi]
 simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die223 hi]
 all_goals ring1
private theorem expand00000(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))) =
  (1)*T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
  (5)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
  (10)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (10)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (5)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0000 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand00001(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))) =
  (-2)*T (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))) +
  (-8)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))) +
  (1)*z^2*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
  (-12)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (4)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (-8)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (6)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (-2)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (4)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0001 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand00002(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) =
  (24)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) +
  (1)*z^3*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
  (36)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
  (4)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (24)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
  (6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (6)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (4)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0002 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
 all_goals ring1
private theorem expand00003(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))) =
  (1)*z^4*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))) +
  (4)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0003 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand00011(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) =
  (12)*z^1*T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) +
  (-4)*z^2*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))) +
  (12)*z^2*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
  (-12)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (4)*z^3*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (-12)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (3)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (-4)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (3)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0011 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi]
 all_goals ring1
private theorem expand00012(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))) =
  (6)*z^2*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) +
  (-2)*z^3*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))) +
  (-36)*z^2*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) +
  (18)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
  (-6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (-12)*z^3*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))) +
  (18)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
  (-6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (3)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (-2)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (3)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0012 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
 all_goals ring1
private theorem expand00013(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) =
  (-2)*z^4*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))) +
  (-6)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (-6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (3)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (-2)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (3)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0013 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand00022(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) =
  (12)*z^3*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))) +
  (36)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (36)*z^3*T (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))) +
  (36)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
  (3)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (12)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (3)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0022 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die133 hi]
 all_goals ring1
private theorem expand00111(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) =
  (12)*z^2*T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) +
  (-8)*z^2*T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) +
  (24)*z^3*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
  (-6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (12)*z^4*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (-12)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (-6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (2)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem expand00112(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))) =
  (4)*z^3*T (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))) +
  (-48)*z^3*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))) +
  (8)*z^4*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
  (6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))) +
  (-4)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (-24)*z^4*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))) +
  (4)*z^5*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (12)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
  (-8)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (-4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (2)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand0112 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1123 hi]
 all_goals ring1
private theorem expand01111(hi:Raw.index H≤6):
  (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) =
  (-32)*z^3*T (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))) +
  (24)*z^4*T (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))) +
  (24)*z^5*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (-8)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (-8)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
 rw[expand1111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem expand000000(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))) =
  (1)*T (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (6)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (15)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (20)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (15)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00000 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand000001(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) =
  (-10)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (1)*z^2*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (-20)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (5)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (-20)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (10)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (-10)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (10)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (-2)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (5)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00001 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi]
 all_goals ring1
private theorem expand000002(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) =
  (1)*z^3*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (60)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
  (5)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (60)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
  (10)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (30)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (10)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (5)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00002 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
 all_goals ring1
private theorem expand000003(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) =
  (1)*z^4*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (5)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (10)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (10)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (5)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00003 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand000011(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) =
  (-4)*z^2*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (24)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
  (-16)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (16)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
  (-24)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (4)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (4)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (-16)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (-4)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00011 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi]
 all_goals ring1
private theorem expand000012(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))) =
  (-2)*z^3*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (24)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
  (-8)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (-48)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) +
  (36)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
  (-12)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (4)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (-12)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))) +
  (24)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (-8)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (-2)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (4)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00012 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi,die1123 hi]
 all_goals ring1
private theorem expand000013(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) =
  (-2)*z^4*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (-8)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (-12)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (-8)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (-2)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (4)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00013 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand000022(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) =
  (48)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (72)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
  (4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (36)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))) +
  (48)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (12)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (4)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00022 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi,die133 hi]
 all_goals ring1
private theorem expand000111(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) =
  (36)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
  (-6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (-8)*z^3*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) +
  (36)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
  (-18)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (12)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (-18)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (3)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (-6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (3)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
 all_goals ring1
private theorem expand000112(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H))))))) =
  (12)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
  (6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))) +
  (-4)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))) +
  (-72)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))) +
  (12)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
  (18)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))) +
  (-12)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (-24)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))) +
  (4)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (18)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (-12)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (3)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (-4)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (3)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand00112 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1123 hi]
 all_goals ring1
private theorem expand001111(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) =
  (24)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))) +
  (-32)*z^4*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))) +
  (48)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))) +
  (-8)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (24)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))) +
  (-16)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (-8)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (2)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))):=by
 rw[expand01111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1222 hi]
 all_goals ring1
private theorem expand0000000(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) =
  (7)*z^1*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (21)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (35)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (35)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (21)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (7)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000000 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
 all_goals ring1
private theorem expand0000001(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) =
  (1)*z^2*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (-30)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (6)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (-40)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (15)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (-30)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (20)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (-12)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (15)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (-2)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000001 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi]
 all_goals ring1
private theorem expand0000002(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))) =
  (1)*z^3*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (120)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (15)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (90)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
  (20)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (36)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
  (15)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000002 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi]
 all_goals ring1
private theorem expand0000003(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) =
  (1)*z^4*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (6)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (15)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (20)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (15)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000003 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32]
 all_goals ring1
private theorem expand0000011(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) =
  (-20)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (1)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (40)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
  (-40)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (5)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (20)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
  (-40)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (10)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (4)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
  (-20)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (10)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (-4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (5)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000011 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi]
 all_goals ring1
private theorem expand0000012(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))))) =
  (-10)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (1)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (60)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (-20)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (5)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (-60)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) +
  (60)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
  (-20)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (10)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (-12)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))) +
  (30)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
  (-10)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (10)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
  (-2)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (5)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000012 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11113 hi,die1123 hi]
 all_goals ring1
private theorem expand0000013(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) =
  (-10)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (-20)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (5)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (-20)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (10)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (-10)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (10)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (-2)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (5)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000013 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi]
 all_goals ring1
private theorem expand0000022(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) =
  (1)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (120)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (5)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (120)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
  (10)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (36)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))) +
  (60)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
  (10)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (12)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
  (5)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000022 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi,die133 hi]
 all_goals ring1
private theorem expand0000111(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) =
  (-6)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (72)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
  (-24)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (-8)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) +
  (48)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
  (-36)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (12)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
  (-24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (-6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (4)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
 all_goals ring1
private theorem expand0000112(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))))) =
  (-4)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (24)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
  (24)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) +
  (-16)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (-96)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) +
  (16)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
  (36)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))) +
  (-24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (4)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (-24)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))) +
  (4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
  (24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
  (-16)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
  (-4)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (4)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand000112 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die11113 hi,die1123 hi]
 all_goals ring1
private theorem expand0001111(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) =
  (72)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))) +
  (-8)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))) +
  (-32)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))) +
  (72)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))) +
  (-24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))) +
  (-24)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))) +
  (3)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (-8)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (3)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))):=by
 rw[expand001111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
 all_goals ring1
private theorem expand00000000(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) =
  (28)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (56)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (70)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (56)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (28)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (8)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000000 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
 all_goals ring1
private theorem expand00000001(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) =
  (7)*z^3*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-70)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (21)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-70)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (35)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-42)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (35)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-14)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (21)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (-2)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (7)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000001 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
 all_goals ring1
private theorem expand00000002(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))) =
  (7)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (21)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (210)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (35)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (126)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
  (35)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (42)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
  (21)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
  (7)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000002 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die11113 hi]
 all_goals ring1
private theorem expand00000003(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) =
  (7)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (21)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (35)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (35)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (21)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (7)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000003 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
 all_goals ring1
private theorem expand00000011(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) =
  (1)*z^4*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-60)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (6)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (60)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-80)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (15)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (24)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-60)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (20)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (4)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (-24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (15)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (-4)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000011 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi]
 all_goals ring1
private theorem expand00000012(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))))) =
  (1)*z^5*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-30)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (6)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (120)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-40)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (15)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-72)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) +
  (90)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-30)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (20)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-12)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))) +
  (36)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
  (-12)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (15)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
  (-2)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (6)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000012 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11113 hi,die1123 hi]
 all_goals ring1
private theorem expand00000013(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) =
  (1)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-30)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-40)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (15)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-30)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (20)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-12)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (15)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (-2)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (6)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000013 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi]
 all_goals ring1
private theorem expand00000022(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))))) =
  (1)*z^6*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (240)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (15)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (180)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
  (20)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (36)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H)))))))) +
  (72)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
  (15)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (12)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
  (6)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000022 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11113 hi,die133 hi]
 all_goals ring1
private theorem expand00000111(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) =
  (-30)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (1)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (120)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-60)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (5)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-8)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) +
  (60)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-60)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (10)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (12)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (-30)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (10)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (-6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (5)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi,die1222 hi]
 all_goals ring1
private theorem expand00000112(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H))))))))) =
  (-20)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (1)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (40)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (60)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-40)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (5)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-120)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) +
  (20)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
  (60)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))) +
  (-40)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (10)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-24)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))) +
  (4)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (30)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
  (-20)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (10)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
  (-4)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (5)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0000112 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi,die11113 hi,die1123 hi]
 all_goals ring1
private theorem expand00001111(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) =
  (-8)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (144)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-32)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))) +
  (1)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (-32)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H)))))))) +
  (96)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))) +
  (-48)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (4)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (24)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))) +
  (-32)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (6)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (-8)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (4)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))):=by
 rw[expand0001111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die11122 hi,die1222 hi]
 all_goals ring1
private theorem expand000000000(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))) =
  (84)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (126)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (126)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (84)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
  (36)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
  (9)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
  (1)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))):=by
 rw[expand00000000 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
 all_goals ring1
private theorem expand000000001(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))))) =
  (28)*z^4*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (-140)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
  (56)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (-112)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
  (70)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (-56)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))) +
  (56)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
  (-16)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
  (28)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
  (-2)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
  (8)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))):=by
 rw[expand00000001 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
 all_goals ring1
private theorem expand000000002(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))))) =
  (28)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (56)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (336)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) +
  (70)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (168)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))))) +
  (56)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
  (48)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))))) +
  (28)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
  (6)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))) +
  (8)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))):=by
 rw[expand00000002 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die11113 hi]
 all_goals ring1
private theorem expand000000011(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))) =
  (7)*z^5*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (-140)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
  (21)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (84)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) +
  (-140)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
  (35)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (28)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))))) +
  (-84)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))) +
  (35)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
  (4)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))) +
  (-28)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
  (21)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
  (-4)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
  (7)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))):=by
 rw[expand00000011 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11122 hi]
 all_goals ring1
private theorem expand000000012(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))))))) =
  (7)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (-70)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
  (21)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (210)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) +
  (-70)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
  (35)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (-84)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) +
  (126)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))))) +
  (-42)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))) +
  (35)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
  (-12)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))))) +
  (42)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))))) +
  (-14)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
  (21)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
  (6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))) +
  (-2)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
  (7)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))):=by
 rw[expand00000012 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11113 hi,die1123 hi]
 all_goals ring1
private theorem expand000000022(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))))) =
  (7)*z^7*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (21)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (420)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) +
  (35)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (252)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))))) +
  (35)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
  (36)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (pd 3 H))))))))) +
  (84)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))))) +
  (21)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
  (12)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))) +
  (7)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
  (1)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))):=by
 rw[expand00000022 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die11113 hi,die133 hi]
 all_goals ring1
private theorem expand000000111(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))))) =
  (1)*z^6*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (-90)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
  (6)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (180)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))))) +
  (-120)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
  (15)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (-8)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (pd 2 H))))))))) +
  (72)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))))) +
  (-90)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))) +
  (20)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
  (12)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))) +
  (-36)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
  (15)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
  (-6)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
  (6)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))):=by
 rw[expand00000111 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die111112 hi,die11122 hi,die1222 hi]
 all_goals ring1
private theorem expand0000000000(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))))) =
  (210)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (252)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (210)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (120)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (45)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
  (10)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
  (1)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))):=by
 rw[expand000000000 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi]
 all_goals ring1
private theorem expand0000000001(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))))) =
  (84)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (-252)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
  (126)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (-168)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
  (126)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (-72)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) +
  (84)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (-18)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
  (36)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
  (-2)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))) +
  (9)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
  (1)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))):=by
 rw[expand000000001 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi]
 all_goals ring1
private theorem expand0000000002(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))))) =
  (84)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (126)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (504)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) +
  (126)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (216)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))))) +
  (84)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (54)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))))) +
  (36)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
  (6)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))))) +
  (9)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))):=by
 rw[expand000000002 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die11113 hi]
 all_goals ring1
private theorem expand0000000011(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))))) =
  (28)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (-280)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
  (56)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (112)*z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))))) +
  (-224)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
  (70)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (32)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))))) +
  (-112)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) +
  (56)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (4)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))) +
  (-32)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
  (28)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
  (-4)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))) +
  (8)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
  (1)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))):=by
 rw[expand000000011 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11122 hi]
 all_goals ring1
private theorem expand0000000012(hi:Raw.index H≤6):
  (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))))))) =
  (28)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (-140)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
  (56)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (336)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) +
  (-112)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
  (70)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (-96)*z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) +
  (168)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))))) +
  (-56)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) +
  (56)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (-12)*z^8*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))))) +
  (48)*z^9*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))))) +
  (-16)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
  (28)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
  (6)*z^10*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))))) +
  (-2)*z^11*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))) +
  (8)*z^12*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
  (1)*z^13*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))):=by
 rw[expand000000012 α β hi]
 simp only[jet0,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,add_zero,mul_zero,one_mul,map_zero,flip10,flip20,flip21,flip30,flip31,flip32,die1111111 hi,die111112 hi,die11113 hi,die1123 hi]
 all_goals ring1
theorem forceC0(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 3-1)∣T (crest H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 3)) h
 apply cancel_line (m:=min m 3) (w:=1)
 apply strip_unit (small_unit (n:=2) Dp Dp)
 have eq:(2:Form k)*(z^1*T (crest H)) =
  ((-6)*z^0)*(pd 0 (pd 2 (pd 2 (T H)))) +
  ((-6)*z^0)*(pd 1 (pd 1 (pd 2 (T H)))) +
  ((12)*z^1)*(pd 0 (pd 1 (pd 2 (T H)))) +
  ((2)*z^1)*(pd 1 (pd 1 (pd 1 (T H)))) +
  z^3*((36)*z^1*T (pd 0 (pd 0 (pd 3 H))) +
  (-6)*z^3*T (pd 0 (pd 0 (pd 1 H))) +
  (-2)*z^4*T (pd 0 (pd 0 (pd 0 H))) +
  (12)*z^2*T (pd 0 (pd 0 (pd 2 H))) +
  (24)*z^1*T (pd 0 (pd 1 (pd 2 H)))):=by
  rw[expand022 α β hi,expand112 α β hi,expand012 α β hi,expand111 α β hi]
  simp only[crest,joint,pderiv_mul,numeral,lp,l1,map_add,map_mul,map_ofNat,map_neg,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 2 (partial_local 2 h₀))) _)
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 2 h₀))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 h₀))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 h₀))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 3)) _))
theorem forceC1(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 4-2)∣T (pd 0 (crest H)):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 4)) h
 apply cancel_line (m:=min m 4) (w:=2)
 apply strip_unit (small_unit (n:=2) Dp Dp)
 have eq:(2:Form k)*(z^2*T (pd 0 (crest H))) =
  ((-6)*z^0)*(pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
  ((-6)*z^0)*(pd 0 (pd 1 (pd 1 (pd 2 (T H))))) +
  ((12)*z^1)*(pd 0 (pd 0 (pd 1 (pd 2 (T H))))) +
  ((2)*z^1)*(pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
  z^4*((36)*z^0*T (pd 0 (pd 0 (pd 1 (pd 3 H)))) +
  (-6)*z^2*T (pd 0 (pd 0 (pd 1 (pd 1 H)))) +
  (36)*z^1*T (pd 0 (pd 0 (pd 0 (pd 3 H)))) +
  (-8)*z^3*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (-2)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 H)))) +
  (36)*z^1*T (pd 0 (pd 0 (pd 1 (pd 2 H)))) +
  (12)*z^2*T (pd 0 (pd 0 (pd 0 (pd 2 H)))) +
  (24)*z^0*T (pd 0 (pd 1 (pd 1 (pd 2 H))))):=by
  rw[expand0022 α β hi,expand0112 α β hi,expand0012 α β hi,expand0111 α β hi]
  simp only[crest,joint,pderiv_mul,numeral,lp,l1,map_add,map_mul,map_ofNat,map_neg,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 4)) _))
theorem forceC2(hi:Raw.index H≤6)(hz:joint H=0)
  (h:z^m∣T H):z^(min m 5-3)∣T (pd 0 (pd 0 (crest H))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 5)) h
 apply cancel_line (m:=min m 5) (w:=3)
 apply strip_unit (small_unit (n:=2) Dp Dp)
 have eq:(2:Form k)*(z^3*T (pd 0 (pd 0 (crest H)))) =
  ((-6)*z^0)*(pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))) +
  ((-8)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))) +
  ((-12)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))) +
  ((-2)*z^0)*(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((24)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))) +
  ((10)*z^1)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))) +
  ((-4)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))) +
  ((-8)*z^2)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))) +
  z^5*((14)*z^1*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))) +
  (24)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))) +
  (20)*z^2*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))) +
  (24)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))) +
  (16)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))) +
  (6)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))) +
  (12)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))) +
  (8)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))) +
  (-4)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))) +
  (8)*z^0*T (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))) +
  (4)*z^0*T (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))):=by
  rw[expand00022 α β hi,expand00013 α β hi,expand00112 α β hi,expand01111 α β hi,expand00012 α β hi,expand00111 α β hi,expand00002 α β hi,expand00011 α β hi]
  have hj:T (pd 0 (joint H))=0:=by rw[hz];simp
  simp only[joint,pderiv_mul,numeral,lp,l1,map_add,map_mul,map_ofNat,map_neg,map_zero,mul_zero,zero_mul,add_zero,zero_add] at hj
  simp only[crest,joint,pderiv_mul,numeral,lp,l1,map_add,map_mul,map_ofNat,map_neg,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  linear_combination (24)*z^3*hj
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 5)) _))
theorem forceC3(hi:Raw.index H≤6)(hz:joint H=0)
  (h:z^m∣T H):z^(min m 6-4)∣T (pd 0 (pd 0 (pd 0 (crest H)))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 6)) h
 apply cancel_line (m:=min m 6) (w:=4)
 apply strip_unit (small_unit (n:=40) Dp Dp)
 have eq:(40:Form k)*(z^4*T (pd 0 (pd 0 (pd 0 (crest H))))) =
  ((-120)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))) +
  ((-180)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))) +
  ((-300)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H))))))) +
  ((-75)*z^0)*(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((84)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))) +
  ((600)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))) +
  ((340)*z^1)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))) +
  ((-126)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))) +
  ((-315)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))) +
  ((42)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))) +
  z^6*((15)*z^0*T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))) +
  (20)*z^1*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))) +
  (540)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))) +
  (45)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))) +
  (396)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))) +
  (90)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))) +
  (50)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))) +
  (240)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))) +
  (60)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))) +
  (-96)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))) +
  (180)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))):=by
  rw[expand000022 α β hi,expand000013 α β hi,expand000112 α β hi,expand001111 α β hi,expand000003 α β hi,expand000012 α β hi,expand000111 α β hi,expand000002 α β hi,expand000011 α β hi,expand000001 α β hi]
  have hj:T (pd 0 (pd 0 (joint H)))=0:=by rw[hz];simp
  simp only[joint,pderiv_mul,numeral,lp,l1,map_add,map_mul,map_ofNat,map_neg,map_zero,mul_zero,zero_mul,add_zero,zero_add] at hj
  simp only[crest,joint,pderiv_mul,numeral,lp,l1,map_add,map_mul,map_ofNat,map_neg,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  linear_combination (720)*z^4*hj
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 6)) _))
theorem forceC4(hi:Raw.index H≤6)(hz:joint H=0)
  (h:z^m∣T H):z^(min m 7-5)∣T (pd 0 (pd 0 (pd 0 (pd 0 (crest H))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 7)) h
 apply cancel_line (m:=min m 7) (w:=5)
 apply strip_unit (small_unit (n:=35) Dp Dp)
 have eq:(35:Form k)*(z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (crest H)))))) =
  ((-105)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))) +
  ((-168)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H)))))))) +
  ((-315)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H)))))))) +
  ((-105)*z^0)*(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((84)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H)))))))) +
  ((630)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))))) +
  ((455)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))) +
  ((-154)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))) +
  ((-462)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))) +
  ((105)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))) +
  ((-5)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))) +
  z^7*((35)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))) +
  (70)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))) +
  (504)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))) +
  (105)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))) +
  (294)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))) +
  (105)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))) +
  (40)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))) +
  (210)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))) +
  (-84)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))) +
  (168)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))):=by
  rw[expand0000022 α β hi,expand0000013 α β hi,expand0000112 α β hi,expand0001111 α β hi,expand0000003 α β hi,expand0000012 α β hi,expand0000111 α β hi,expand0000002 α β hi,expand0000011 α β hi,expand0000001 α β hi,expand0000000 α β hi]
  have hj:T (pd 0 (pd 0 (pd 0 (joint H))))=0:=by rw[hz];simp
  simp only[joint,pderiv_mul,numeral,lp,l1,map_add,map_mul,map_ofNat,map_neg,map_zero,mul_zero,zero_mul,add_zero,zero_add] at hj
  simp only[crest,joint,pderiv_mul,numeral,lp,l1,map_add,map_mul,map_ofNat,map_neg,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  linear_combination (840)*z^5*hj
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 7)) _))
theorem forceC5(hi:Raw.index H≤6)(hz:joint H=0)
  (h:z^m∣T H):z^(min m 8-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (crest H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=6)
 apply strip_unit (small_unit (n:=56) Dp Dp)
 have eq:(56:Form k)*(z^6*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (crest H))))))) =
  ((-168)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H))))))))) +
  ((-280)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 (T H))))))))) +
  ((-588)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (T H))))))))) +
  ((-245)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((152)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 (T H))))))))) +
  ((1176)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))))) +
  ((1036)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H))))))))) +
  ((-320)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))) +
  ((-1120)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))) +
  ((328)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))) +
  ((-26)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))) +
  z^8*((105)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))) +
  (196)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))) +
  (840)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))) +
  (238)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))) +
  (408)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))) +
  (180)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))) +
  (55)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))) +
  (336)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))) +
  (-56)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))) +
  (-128)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))) +
  (280)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))):=by
  rw[expand00000022 α β hi,expand00000013 α β hi,expand00000112 α β hi,expand00001111 α β hi,expand00000003 α β hi,expand00000012 α β hi,expand00000111 α β hi,expand00000002 α β hi,expand00000011 α β hi,expand00000001 α β hi,expand00000000 α β hi]
  have hj:T (pd 0 (pd 0 (pd 0 (pd 0 (joint H)))))=0:=by rw[hz];simp
  simp only[joint,pderiv_mul,numeral,lp,l1,map_add,map_mul,map_ofNat,map_neg,map_zero,mul_zero,zero_mul,add_zero,zero_add] at hj
  simp only[crest,joint,pderiv_mul,numeral,lp,l1,map_add,map_mul,map_ofNat,map_neg,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  linear_combination (1680)*z^6*hj
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _))
theorem forceC6(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 8-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (crest H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=7)
 apply strip_unit (small_unit (n:=84) Dp Dp)
 have eq:(84:Form k)*(z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (crest H)))))))) =
  ((-252)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 (T H)))))))))) +
  ((72)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))))))) +
  ((84)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (T H)))))))))) +
  ((270)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))))) +
  ((-180)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))) +
  ((90)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))))) +
  ((-91)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))) +
  z^8*((-1638)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (-2394)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (9072)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))))) +
  (-1596)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
  (5184)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))))) +
  (-504)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
  (972)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))) +
  (-45)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
  (7)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
  (504)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))) +
  (864)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))))) +
  (432)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
  (108)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
  (-1008)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))))) +
  (-288)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))):=by
  rw[expand000000022 α β hi,expand000000012 α β hi,expand000000111 α β hi,expand000000002 α β hi,expand000000011 α β hi,expand000000001 α β hi,expand000000000 α β hi]
  simp only[crest,joint,pderiv_mul,numeral,lp,l1,map_add,map_mul,map_ofNat,map_neg,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀))))))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀))))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _))
theorem forceJ0(hi:Raw.index H≤6)(ht:pd 2 (pd 2 (pd 2 H))=0)
  (h:z^m∣T H):z^(min m 8-3)∣T (joint H):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=3)
 apply strip_unit (small_unit (n:=24) Dp Dp)
 have eq:(24:Form k)*(z^3*T (joint H)) =
  ((-6)*z^0)*(pd 0 (pd 1 (pd 2 (pd 2 (T H))))) +
  ((-6)*z^0)*(pd 0 (pd 1 (pd 1 (pd 3 (T H))))) +
  ((-4)*z^0)*(pd 1 (pd 1 (pd 1 (pd 2 (T H))))) +
  ((6)*z^1)*(pd 0 (pd 0 (pd 2 (pd 2 (T H))))) +
  ((12)*z^1)*(pd 0 (pd 0 (pd 1 (pd 3 (T H))))) +
  ((24)*z^1)*(pd 0 (pd 1 (pd 1 (pd 2 (T H))))) +
  ((3)*z^1)*(pd 1 (pd 1 (pd 1 (pd 1 (T H))))) +
  ((-4)*z^2)*(pd 0 (pd 0 (pd 0 (pd 3 (T H))))) +
  ((-24)*z^2)*(pd 0 (pd 0 (pd 1 (pd 2 (T H))))) +
  ((-10)*z^2)*(pd 0 (pd 1 (pd 1 (pd 1 (T H))))) +
  ((4)*z^3)*(pd 0 (pd 0 (pd 0 (pd 2 (T H))))) +
  ((6)*z^3)*(pd 0 (pd 0 (pd 1 (pd 1 (T H))))) +
  z^8*((-2)*z^0*T (pd 0 (pd 0 (pd 0 (pd 1 H)))) +
  (-1)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 H))))):=by
  rw[expand0122 α β hi,expand0113 α β hi,expand1112 α β hi,expand0022 α β hi,expand0013 α β hi,expand0112 α β hi,expand1111 α β hi,expand0003 α β hi,expand0012 α β hi,expand0111 α β hi,expand0002 α β hi,expand0011 α β hi]
  simp only[crest,joint,pderiv_mul,numeral,lp,l1,map_add,map_mul,map_ofNat,map_neg,map_zero,mul_zero,zero_mul,add_zero,zero_add,ht]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 2 (partial_local 2 h₀)))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 3 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 2 (partial_local 2 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 3 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 2 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 1 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 3 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 1 (partial_local 1 (partial_local 1 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _))
theorem forceJ5(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 8-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (joint H)))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=7)
 apply strip_unit (small_unit (n:=1008) Dp Dp)
 have eq:(1008:Form k)*(z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (joint H))))))) =
  ((-72)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H)))))))))) +
  ((48)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H)))))))))) +
  ((12)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H)))))))))) +
  ((24)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H)))))))))) +
  ((-19)*z^4)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H)))))))))) +
  z^8*((-378)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (-672)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H))))))))) +
  (-546)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H))))))))) +
  (1008)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H))))))))) +
  (-672)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H))))))))) +
  (-336)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H))))))))) +
  (-864)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H))))))))) +
  (720)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H))))))))) +
  (-288)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H))))))))) +
  (-72)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H))))))))) +
  (144)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H))))))))) +
  (-48)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H))))))))) +
  (15)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H))))))))) +
  (7)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H))))))))) +
  (-336)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H))))))))) +
  (-48)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H)))))))))):=by
  rw[expand000000012 α β hi,expand000000002 α β hi,expand000000011 α β hi,expand000000001 α β hi,expand000000000 α β hi]
  simp only[crest,joint,pderiv_mul,numeral,lp,l1,map_add,map_mul,map_ofNat,map_neg,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀))))))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀))))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀))))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀))))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀))))))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _))
theorem forceJ6(hi:Raw.index H≤6)
  (h:z^m∣T H):z^(min m 8-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (joint H))))))):=by
 have h₀:=dvd_trans (pow_dvd_pow _ (min_le_left m 8)) h
 apply cancel_line (m:=min m 8) (w:=7)
 apply strip_unit (small_unit (n:=5040) Dp Dp)
 have eq:(5040:Form k)*(z^7*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (joint H)))))))) =
  ((-315)*z^0)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (T H))))))))))) +
  ((220)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (T H))))))))))) +
  ((45)*z^1)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (T H))))))))))) +
  ((125)*z^2)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (T H))))))))))) +
  ((-102)*z^3)*(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (T H))))))))))) +
  z^8*((-2646)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (-4200)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))))) +
  (-3150)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (5400)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 3 H)))))))))) +
  (-3600)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 2 H)))))))))) +
  (-1620)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 H)))))))))) +
  (-3780)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 3 H)))))))))) +
  (3240)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 3 H)))))))))) +
  (-1350)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 H)))))))))) +
  (-270)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 H)))))))))) +
  (570)*z^2*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 3 H)))))))))) +
  (-200)*z^3*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 H)))))))))) +
  (75)*z^4*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 H)))))))))) +
  (27)*z^5*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 H)))))))))) +
  (-1440)*z^0*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 2 H)))))))))) +
  (-180)*z^1*T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 2 (pd 2 H))))))))))):=by
  rw[expand0000000012 α β hi,expand0000000002 α β hi,expand0000000011 α β hi,expand0000000001 α β hi,expand0000000000 α β hi]
  simp only[crest,joint,pderiv_mul,numeral,lp,l1,map_add,map_mul,map_ofNat,map_neg,map_zero,mul_zero,zero_mul,add_zero,zero_add]
  ring1
 rw[Nat.cast_ofNat,eq]
 exact(dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 2 h₀)))))))))) _)
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 2 h₀)))))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 (partial_local 1 h₀)))))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 1 h₀)))))))))) _))
  (dvd_mul_of_dvd_right (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 (partial_local 0 h₀)))))))))) _))
  (dvd_mul_of_dvd_left (pow_dvd_pow _ (min_le_right m 8)) _))
end Basis8
end Triple
end Aster71.Contact
end
end SlopeRows
end
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Triple.Basis8
open MvPolynomial Finset Raw
open scoped Classical
open Aster71.Bevel
open Aster71.Contact.Triple.LineEight
local notation "Coord" => Fin 4
variable{k:Type} [Field k][CharP k 2130706433]{b n d w:ℕ}{H F G:Form k}
local notation "pd" => MvPolynomial.pderiv
structure Slice(H F:Form k) (n w:ℕ):Prop where
 bound:∀x∈F.support,x.degree+n≤11∧ord x≤w ∧
  ∀d:ℕ,(F.coeff x).natDegree+d*x.degree+n*d≤altitude d H
theorem Slice.start(hu:Raw.index H=6)(hb:H.totalDegree≤11):Slice H H 0 6:=by
 constructor
 intro x hx
 exact⟨(le_totalDegree hx).trans hb,(Finset.le_sup (f:=ord) hx).trans hu.le,
  fun d=>by simpa using Raw.ceiling d H x hx⟩
theorem Slice.step(h:Slice H F n w)(i:Coord):Slice H (pd i F) (n+1) (w-i.val):=by
 constructor
 intro x hx
 have he:=mem_support_iff.mp hx
 rw[coeff_pderiv] at he
 obtain⟨hs,hi,hc⟩:=h.bound _ (mem_support_iff.mpr (left_ne_zero_of_mul he))
 rw[map_add Finsupp.degree,Finsupp.degree_single] at hs
 rw[ord,map_add,Finsupp.weight_single] at hi
 simp only[one_smul,smul_eq_mul,one_mul] at hi
 refine⟨by omega,by unfold ord;omega,?_⟩
 intro d
 specialize hc d
 rw[map_add Finsupp.degree,Finsupp.degree_single,mul_add,mul_one] at hc
 have hx':((x i:Polynomial k)+1).natDegree=0:=by
  rw[←map_natCast (Polynomial.C (R:=k)),←map_one (Polynomial.C (R:=k)),←map_add]
  exact Polynomial.natDegree_C _
 rw[coeff_pderiv,Nat.add_mul,one_mul]
 have ht:=Polynomial.natDegree_mul_le (p:=F.coeff (x+Finsupp.single i 1))
  (q:=((x i:Polynomial k)+1))
 rw[hx'] at ht
 omega
theorem Slice.plus(hf:Slice H F n w)(hg:Slice H G n w):Slice H (F+G) n w:=by
 constructor
 intro x hx
 by_cases hF:x∈F.support
 · obtain⟨hs,hi,hh⟩:=hf.bound _ hF
   refine⟨hs,hi,?_⟩
   intro d
   rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
   by_cases hG:x∈G.support
   · have hl:=hh d
     have hr:=(hg.bound _ hG).2.2 d
     have hu:=Polynomial.natDegree_add_le (F.coeff x) (G.coeff x)
     omega
   rw[notMem_support_iff.mp hG,add_zero]
   exact hh d
 have hG:=(mem_union.mp (support_add hx)).resolve_left hF
 obtain⟨hs,hi,hh⟩:=hg.bound _ hG
 refine⟨hs,hi,?_⟩
 intro d
 rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply,notMem_support_iff.mp hF,zero_add]
 exact hh d
theorem Slice.negative(h:Slice H F n w):Slice H (-F) n w:=by
 constructor
 intro x hx
 have hF:x∈F.support:=by simpa only[mem_support_iff,coeff_neg,neg_ne_zero] using hx
 obtain⟨hs,hi,hh⟩:=h.bound _ hF
 refine⟨hs,hi,?_⟩
 intro d
 rw[coeff_neg,Polynomial.natDegree_neg]
 exact hh d
theorem Slice.scale(h:Slice H F n w)(b:ℕ):Slice H ((b:Form k)*F) n w:=by
 induction b with
 | zero=>constructor;simp
 | succ b ih=>rw[Nat.cast_succ,add_mul,one_mul];exact ih.plus h
theorem Slice.degree(h:Slice H F n w):F.totalDegree≤11-n:=by
 apply Finset.sup_le
 intro x hx
 have:=(h.bound x hx).1
 change x.degree≤11-n
 omega
theorem Slice.idx(h:Slice H F n w):Raw.index F≤w:=
 Finset.sup_le fun x hx=>(h.bound x hx).2.1
theorem Slice.cost(h:Slice H F n w)(d:ℕ)(hn:F≠0):
  altitude d F+n*d≤altitude d H:=by
 obtain⟨x,hx⟩:=support_nonempty.mpr hn
 have hd:n*d≤altitude d H:=(Nat.le_add_left ..).trans ((h.bound x hx).2.2 d)
 apply(Nat.le_sub_iff_add_le hd).mp
 exact altitude_iff.mpr fun y hy=>(Nat.le_sub_iff_add_le hd).mpr ((h.bound y hy).2.2 d)
theorem Slice.flatten(h:Slice H F 3 0)(hn:F≠0)(d:ℕ):
  ∃P:Polynomial (Polynomial k),Odd.lift P=F∧P≠0∧P.natDegree≤8 ∧
   Odd.height d P+d*3≤altitude d H:=by
 have hs (x:Shape) (hx:x∈F.support):x=Finsupp.single 0 (x 0):=by
  have hw:=(h.bound x hx).2.1
  rw[ord_eq] at hw
  ext i
  fin_cases i<;>simp[show x 1=0 by omega,show x 2=0 by omega,show x 3=0 by omega]
 obtain⟨P,hp⟩:=Odd.from_single (G:=F) hs
 have hp':P≠0:=by intro he;exact hn (hp.symm.trans (by simp[he,Odd.lift]))
 have hy (i:ℕ) (hc:P.coeff i≠0):Finsupp.single 0 i∈F.support:=by
  rwa[mem_support_iff,←hp,Odd.lift_coeff]
 refine⟨P,hp,hp',?_,?_⟩
 · have h':=(h.bound _ (hy _ (Polynomial.leadingCoeff_ne_zero.mpr hp'))).1
   rw[Finsupp.degree_single] at h'
   omega
 have hv:Odd.height d P≤altitude d F:=by
  refine Odd.height_upper hp' fun i hc=> ?_
  have hx:=Raw.ceiling d _ _ (hy i hc)
  rwa[←hp,Odd.lift_coeff,Finsupp.degree_single,hp] at hx
 rw[Nat.mul_comm d]
 exact(Nat.add_le_add_right hv _).trans (h.cost d hn)
theorem sliceJoint(h:Slice H H 0 6):Slice H (joint H) 4 0:=by
 refine Slice.plus (Slice.plus ?_ ?_) ?_
 · rw[←Nat.cast_ofNat (n:=6)];exact((((h.step 3).step 2).step 1).step 0).scale 6
 · exact(((h.step 2).step 2).step 1).step 1
 exact(((h.step 3).step 1).step 1).step 1
theorem sliceCrest(h:Slice H H 0 6):Slice H (crest H) 3 0:=by
 refine Slice.negative (Slice.plus (Slice.plus ?_ ?_) ?_)
 · rw[←Nat.cast_ofNat (n:=8)];exact(((h.step 2).step 2).step 2).scale 8
 · rw[←Nat.cast_ofNat (n:=72)];exact(((h.step 3).step 2).step 1).scale 72
 rw[←Nat.cast_ofNat (n:=108)];exact(((h.step 3).step 3).step 0).scale 108
theorem noCube(h:Bevel.topPair H=2):pd 2 (pd 2 (pd 2 H))=0:=by
 by_contra hn
 obtain⟨x,hx⟩:=support_nonempty.mpr hn
 have hv:=step_mem 2 3 (H:=H) (x:=x) hx
 have hu:=(Finset.le_sup (f:=Finsupp.weight DoubleCut.tag) hv).trans h.le
 rw[DoubleCut.tag_eq] at hu
 simp only[Finsupp.add_apply,Finsupp.single_eq_same] at hu
 omega
end Aster71.Contact.Triple.Basis8
end
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
section EightBasis
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
open Bevel
variable{F G:Form k}{α β:k}
open Contact.Triple.LineEight
private theorem aux8step(h:HugeStep H F b 0)(j:ℕ):
  HugeStep H (iter 0 j F) (b+j) 0:=by
 induction j with
 | zero=>exact h
 | succ j ih=>
  rw[iter_more]
  exact ih.step 0
private theorem aux8extra(hr:Raw.index F≤0)
  (hp:lineX α^m∣tube α β F)(hz:iter 0 (n+1) F=0)(j:ℕ):
  lineX α^(m-n)∣tube α β (iter 0 j F):=by
 by_cases hj:j≤n
 · exact(pow_dvd_pow _ (Nat.sub_le_sub_left hj m)).trans (flat_jet_iter hr hp j)
 obtain⟨l,hl⟩:=Nat.exists_eq_add_of_le (show n+1≤j by omega)
 have hzero:iter 0 j F=0:=by
  rw[hl,add_comm]
  unfold iter at hz ⊢
  rw[Function.iterate_add_apply,hz]
  exact iter_null l
 rw[hzero,map_zero]
 exact dvd_zero _
private theorem aux8fall(ho:Raw.index H≤6)(hz:crest H=0)
  (h:lineX α^m∣tube α β H):
  lineX α^(min m 8-6)∣tube α β (iter 0 6 (pd 3 (pd 3 H))):=by
 by_cases hm:8≤ m
 · rw[show min m 8-6=2 by omega]
   exact floor8t ho h hm hz
 by_cases hm':7≤ m
 · rw[show min m 8-6=1 by omega,pow_one]
   exact three_extract (n:=5) h (by omega) Dp ho hz
 rw[show min m 8-6=0 by omega,pow_zero]
 exact one_dvd _
theorem Trace.zeroEightBasis(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H=2)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hb:H.totalDegree≤11)(hz:crest H=0)(hd:600<D.natDegree):
  1493725≤(∑i,(8-μ i))+altitude (131071+D.natDegree) H:=by
 let F:=pd 3 (pd 3 H)
 have h0:HugeStep H F 2 0:=((HugeStep.start hu (hb.trans Dp)).step 3).step 3
 have h6:=aux8step h0 6
 have h8:=aux8step h0 8
 by_cases hn8:iter 0 8 F≠0
 · have drop (i:I):lineX (grid ρ i)^(min (μ i) 8-7) ∣
     tube (grid ρ i) (word ρ fam i) (iter 0 8 F):=by
    by_cases hm:8≤μ i
    · rw[show min (μ i) 8-7=1 by omega,pow_one]
      exact three_extract (n:=7) (hp i).divides hm Dp hu.le hz
    rw[show min (μ i) 8-7=0 by omega,pow_zero]
    exact one_dvd _
   have hv:=τ.collectWide g hh hu (HugeStep.base (n:=8) h8) hn8 8 7 1
    Dp drop (by
     intro i j _
     rw[show min (μ i) 8-7-1=0 by omega,pow_zero]
     exact one_dvd _)
   apply le_trans _ hv
   clear * - hd
   omega
 replace hn8:=not_ne_iff.mp hn8
 by_cases hn6:iter 0 6 F≠0
 · have drop (i:I):lineX (grid ρ i)^(min (μ i) 8-6) ∣
     tube (grid ρ i) (word ρ fam i) (iter 0 6 F):=
    aux8fall hu.le hz (hp i).divides
   have hn:iter 0 2 (iter 0 6 F)=0:=by
    change iter 0 (2+6) F=0 at hn8
    unfold iter at hn8 ⊢
    rw[Function.iterate_add_apply] at hn8
    exact hn8
   have hv:=τ.collectWide g hh hu (HugeStep.base (n:=6) h6) hn6 8 6 1
    Dp drop (fun i j _=>aux8extra (n:=1) h6.index (drop i) hn j)
   apply le_trans _ hv
   clear * - hd
   omega
 replace hn6:=not_ne_iff.mp hn6
 have drop (i:I):lineX (grid ρ i)^(min (μ i) 8-2)∣tube (grid ρ i) (word ρ fam i) F:=
  (pow_dvd_pow _ (by omega:min (μ i) 8-2≤μ i-1-1)).trans (partial_drop (partial_drop (hp i).divides))
 have extra (i:I) (j:ℕ) (_:j≤10):lineX (grid ρ i)^(min (μ i) 8-2-4) ∣
   tube (grid ρ i) (word ρ fam i) (iter 0 j F):=by
  by_cases hj:j≤4
  · exact(pow_dvd_pow _ (Nat.sub_le_sub_left hj _)).trans (flat_jet_iter h0.index (drop i) j)
  by_cases hj':j=5
  · subst j
    by_cases hm:7≤μ i
    · exact(pow_dvd_pow _ (by omega:min (μ i) 8-2-4≤2)).trans
       (floor7t hu.le (hp i).divides hm hz)
    rw[show min (μ i) 8-2-4=0 by omega,pow_zero]
    exact one_dvd _
  obtain⟨l,hl⟩:=Nat.exists_eq_add_of_le (show 6≤j by omega)
  have hzero:iter 0 j F=0:=by
   rw[hl,add_comm]
   unfold iter at hn6 ⊢
   rw[Function.iterate_add_apply,hn6]
   exact iter_null l
  rw[hzero,map_zero]
  exact dvd_zero _
 have hv:=τ.collectWide g hh hu (HugeStep.base (n:=0) h0) (twice_ne ht) 8 2 4
  Dp drop extra
 apply le_trans _ hv
 clear * - hd
 omega
open Aster71.Contact.Triple.Basis8
private theorem majorJet(j:ℕ)(hl:j≤8)
  (hu:Raw.index H≤6)(hw:Raw.index (crest H)≤0)(hj:Aster71.Contact.Triple.Basis8.joint H=0)
  (h:lineX α^m∣tube α β H):
  lineX α^(Odd.Basis.due m j)∣tube α β (iter 0 j (crest H)):=by
 unfold Odd.Basis.due
 have hbase:=flat_jet_iter hw (crest_drop hu h) j
 by_cases ha:(2*min m 8-2*j)/3≤ min m 8-2-j
 · rw[max_eq_left ha]
   exact hbase
 rw[max_eq_right (by omega)]
 interval_cases j
 · exact(pow_dvd_pow _ (by omega:(2*min m 8-2*0)/3≤ min m 3-1)).trans (forceC0 α β hu h)
 · exact(pow_dvd_pow _ (by omega:(2*min m 8-2*1)/3≤ min m 4-2)).trans (forceC1 α β hu h)
 · exact(pow_dvd_pow _ (by omega:(2*min m 8-2*2)/3≤ min m 5-3)).trans (forceC2 α β hu hj h)
 · exact(pow_dvd_pow _ (by omega:(2*min m 8-2*3)/3≤ min m 6-4)).trans (forceC3 α β hu hj h)
 · exact(pow_dvd_pow _ (by omega:(2*min m 8-2*4)/3≤ min m 7-5)).trans (forceC4 α β hu hj h)
 · exact(pow_dvd_pow _ (by omega:(2*min m 8-2*5)/3≤ min m 8-6)).trans (forceC5 α β hu hj h)
 · exact(pow_dvd_pow _ (by omega:(2*min m 8-2*6)/3≤ min m 8-7)).trans (forceC6 α β hu h)
 · omega
 · omega
theorem Trace.eightBasis(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H=2)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hb:H.totalDegree≤11)(hq:Bevel.topPair H=2)(_hs:topSlope H≤14)
  (hd:600<D.natDegree):
  1493725≤(∑i,(8-μ i))+altitude (131071+D.natDegree) H:=by
 by_cases hz:crest H=0
 · exact τ.zeroEightBasis g hh hu ht hp hb hz hd
 have hs:=Slice.start hu hb
 have hj:=sliceJoint hs
 have h0:HugeStep H (Aster71.Contact.Triple.Basis8.joint H) 4 0:=⟨hj.degree.trans Dp,hj.idx,hj.cost⟩
 have h6:=aux8step h0 6
 by_cases hn6:iter 0 6 (Aster71.Contact.Triple.Basis8.joint H)≠0
 · have drop (i:I):lineX (grid ρ i)^(min (μ i) 8-7) ∣
     tube (grid ρ i) (word ρ fam i) (iter 0 6 (Aster71.Contact.Triple.Basis8.joint H)):=
    forceJ6 _ _ hu.le (hp i).divides
   have hv:=τ.collectWide g hh hu (HugeStep.base (n:=8) h6) hn6 8 7 1
    Dp drop (by
     intro i j _
     rw[show min (μ i) 8-7-1=0 by omega,pow_zero]
     exact one_dvd _)
   apply le_trans _ hv
   clear * - hd
   omega
 replace hn6:=not_ne_iff.mp hn6
 by_cases hn:Aster71.Contact.Triple.Basis8.joint H≠0
 · have drop (i:I):lineX (grid ρ i)^(min (μ i) 8-3) ∣
     tube (grid ρ i) (word ρ fam i) (Aster71.Contact.Triple.Basis8.joint H):=
    forceJ0 _ _ hu.le (noCube hq) (hp i).divides
   have extra (i:I) (j:ℕ) (_:j≤10):lineX (grid ρ i)^(min (μ i) 8-3-4) ∣
     tube (grid ρ i) (word ρ fam i) (iter 0 j (Aster71.Contact.Triple.Basis8.joint H)):=by
    by_cases hj':j≤4
    · exact(pow_dvd_pow _ (Nat.sub_le_sub_left hj' _)).trans (flat_jet_iter h0.index (drop i) j)
    by_cases he:j=5
    · rw[he,Nat.sub_sub]
      exact forceJ5 _ _ hu.le (hp i).divides
    obtain⟨l,hl⟩:=Nat.exists_eq_add_of_le (show 6≤j by omega)
    have hzero:iter 0 j (Aster71.Contact.Triple.Basis8.joint H)=0:=by
     rw[hl,add_comm]
     unfold iter at hn6 ⊢
     rw[Function.iterate_add_apply,hn6]
     exact iter_null l
    rw[hzero,map_zero]
    exact dvd_zero _
   have hv:=τ.collectWide g hh hu (HugeStep.base (n:=2) h0) hn 8 3 4
    Dp drop extra
   apply le_trans _ hv
   clear * - hd
   omega
 replace hn:=not_ne_iff.mp hn
 have hc:=sliceCrest hs
 obtain⟨P,he,hn',hR,hM⟩:=hc.flatten hz (131071+D.natDegree)
 have hv:Odd.Basis.PaidJets (grid ρ) (word ρ fam) μ P:=by
  intro i j h
  exact mapCut he (by omega) (majorJet j h hu.le hc.idx hn (hp i).divides)
 exact Odd.Basis.contact τ.oddSamples (by have:=τ.tight;omega) (by omega) hn' hR hv hM
end Aster71.Swell
end
end EightBasis
end
/- End quadratic degree eleven. -/
end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
-- begin weight-six quadratic reserves
noncomputable section
namespace Aster71.Odd
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
open Polynomial Finset
open scoped Classical
set_option maxHeartbeats 4100000
set_option maxRecDepth 36000
def frontRate:Rate:=⟨0,24900,37550,163500,
 fun i=>([0,21589000000,39419500000,63735785400,86358771366,107394862356,128193495138,148022403800,170994268800,192296234200,212686819670][i]?).getD 0,
 fun j i=>((if j=3 then [0,21589000000,43178000000,64767000000,86356000000,107945000000,129534000000,151123000000,172712000000,194301000000,215890000000] else if j=4 then [0,21589000000,43178000000,64767000000,86358771366,107947771366,129536771366,151125771366,172717542732,194306542732,215895542732] else [0,21589000000,43178000000,64767000000,86356000000,107945000000,129534000000,151123000000,172712000000,194301000000,215890000000])[i]?).getD 0,
 215903385000⟩
def frontRateRows:List Row:=[
  ⟨0,0,100000⟩,
  ⟨100000,50000,0⟩,
  ⟨144300,32700,0⟩,
  ⟨188243,23357,1⟩,
  ⟨241764,16667,0⟩,
  ⟨299862,12517,0⟩,
  ⟨300200,12500,0⟩,
  ⟨370200,10000,0⟩,
  ⟨384754,9617,0⟩,
  ⟨433550,8333,0⟩]
theorem frontRatePaid:Paid frontRate 10 178295 132023:=
 checked (rows:=frontRateRows) (by decide+kernel)
def frontDue(m j:ℕ):=max (min m 9-2-j) ((2*min m 9+2-2*j)/3)
theorem frontCover:Covers frontDue frontRate 100000 9 850200:=by
 intro m i j r a q p hi hj hr
 unfold frontDue at hi hj hr
 change 850200≤0*(2*q+j)+24900*(a+i)+37550*(3*p+2*r)+100000*(9-m)
 omega
theorem nns1:Covers (fun m j=>frontDue (m-1) j) frontRate 100000 10 850200:=by
 intro m i j r a q p hi hj hr
 have h:=frontCover (m-1) i j r a q p hi hj hr
 exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
end Aster71.Odd
end
noncomputable section
namespace Aster71.Contact
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
set_option maxHeartbeats 18000000
set_option maxRecDepth 32000
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
open Aster71.Bevel
namespace LineEight
theorem frNoTriple(hpair:Bevel.topPair H≤2):pd 2 (pd 2 (pd 2 H))=0:=by
 by_contra he
 obtain⟨x,hx⟩:=support_nonempty.mpr he
 have hy:=step_mem 2 3 (H:=H) hx
 have ht:=(Finset.le_sup (f:=Finsupp.weight DoubleCut.tag) hy).trans hpair
 rw[DoubleCut.tag_eq] at ht
 simp at ht
 omega
theorem frNonzero(hu:Raw.index H=6)(he:Clipped.endWeight H=2)
  (hb:H.totalDegree≤13):pd 3 (pd 3 H)≠0:=by
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨x,hx,heq⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (Finsupp.weight Clipped.tag)
 have hp:Finsupp.weight Clipped.tag x=2:=heq.symm.trans he
 rw[Clipped.tag_eq] at hp
 have hq:ord x≤6:=(Finset.le_sup (f:=ord) hx).trans hu.le
 have hv:=cut_ne hx ((le_totalDegree hx).trans (show H.totalDegree≤16 by omega))
 rw[ord_eq] at hq
 unfold cut at hv
 rw[hp,show x 2=0 by omega,show x 1=0 by omega] at hv
 intro hz
 apply hv
 change iter 0 _ (pd 3 (pd 3 H))=0
 rw[hz]
 exact axisNil _
theorem frOver(hf:F.totalDegree≤n)(hj:n<j):iter 0 j F=0:=by
 by_contra he
 obtain⟨x,hx⟩:=support_nonempty.mpr he
 have hg:=(le_totalDegree (step_mem 0 j hx)).trans hf
 change (x+Finsupp.single 0 j).degree≤n at hg
 rw[map_add Finsupp.degree,Finsupp.degree_single] at hg
 omega
theorem frFlat(hi:Raw.index F≤0)(hd:F.totalDegree≤11)(hz:pd 0 F=0):
  F.totalDegree≤0:=by
 apply Finset.sup_le
 intro x hx
 have hw:=(Finset.le_sup (f:=ord) hx).trans hi
 have h:=cut_ne hx ((le_totalDegree hx).trans (show F.totalDegree≤16 by omega))
 rw[ord_eq] at hw
 unfold cut at h
 rw[show x 1=0 by omega,show x 2=0 by omega,show x 3=0 by omega] at h
 change iter 0 (x 0) F≠0 at h
 change x.degree≤0
 rw[deg_eq]
 by_cases h0:x 0=0
 · omega
 obtain⟨r,hr⟩:=Nat.exists_eq_succ_of_ne_zero h0
 rw[hr,iter_next,hz,axisNil] at h
 exact False.elim (h rfl)
structure FrStep(H F:Form k) (b n w:ℕ):Prop where
 size:F.totalDegree≤b-n
 index:Raw.index F≤w
 height:∀d,F≠0→altitude d F+n*d≤altitude d H
theorem FrStep.start(hu:Raw.index H=6)(hb:H.totalDegree≤b):FrStep H H b 0 6:=
 ⟨hb,hu.le,fun d _=>by simp⟩
theorem FrStep.step(h:FrStep H F b n w)(i:Coord):
  FrStep H (pd i F) b (n+1) (w-i.val):=by
 refine⟨(degree_step i h.size).trans (by omega),index_lo i h.index,?_⟩
 intro d hn
 have ht:=h.height d (show F≠0 from fun h=>hn (by rw[h,map_zero]))
 have:=partial_height i hn d
 rw[Nat.add_mul,one_mul];omega
theorem FrStep.add(hf:FrStep H F b n w)(hg:FrStep H G b n w):
  FrStep H (F+G) b n w:=by
 refine⟨(totalDegree_add _ _).trans (max_le hf.size hg.size),?_,?_⟩
 · apply Finset.sup_le
   intro x hx
   rcases mem_union.mp (support_add hx) with hh|hh
   · exact(Finset.le_sup (f:=Finsupp.weight Fin.val) hh).trans hf.index
   · exact(Finset.le_sup (f:=Finsupp.weight Fin.val) hh).trans hg.index
 intro d hn
 have hlim (x:Shape) (hx:x∈(F+G).support):
   ((F+G).coeff x).natDegree+d*x.degree+n*d≤altitude d H:=by
  have hf' (h:x∈F.support):=(Nat.add_le_add_right (Raw.ceiling d F x h) _).trans
   (hf.height d (support_nonempty.mp ⟨x,h⟩))
  have hg' (h:x∈G.support):=(Nat.add_le_add_right (Raw.ceiling d G x h) _).trans
   (hg.height d (support_nonempty.mp ⟨x,h⟩))
  rw[AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  by_cases hf0:x∈F.support
  · by_cases hg0:x∈G.support
    · exact(Nat.add_le_add_right (Nat.add_le_add_right (Polynomial.natDegree_add_le _ _) _) _).trans
       (by have:=hf' hf0;have:=hg' hg0;omega)
    · rw[notMem_support_iff.mp hg0,add_zero]
      exact hf' hf0
  · rw[notMem_support_iff.mp hf0,zero_add]
    exact hg' ((mem_union.mp (support_add hx)).resolve_left hf0)
 obtain⟨x,hx⟩:=support_nonempty.mpr hn
 have hh:n*d≤altitude d H:=(Nat.le_add_left ..).trans (hlim x hx)
 exact(Nat.le_sub_iff_add_le hh).mp (altitude_iff.mpr fun x hx=>
  (Nat.le_sub_iff_add_le hh).mpr (hlim x hx))
theorem FrStep.scale(hf:FrStep H F b n w)(a:ℕ):FrStep H (a•F) b n w:=by
 induction a with
 | zero=>
  rw[zero_smul]
  exact⟨by simp,by simp[Raw.index,weightedTotalDegree],fun d hn=>(hn rfl).elim⟩
 | succ a ih=>rw[succ_nsmul];exact ih.add hf
variable(α β:k)
local notation "T" => tube α β
local notation "z" => lineX α
private theorem frPower{rowX rowY:Form k}{a b:ℕ}(h:rowX^a∣rowY)(h':rowX^b∣rowY):
  rowX^(max a b)∣rowY:=by
 rcases le_total a b with h₀|h₀
 · rwa[max_eq_right h₀]
 rwa[max_eq_left h₀]
private theorem nnf4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (hd:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))).totalDegree≤1)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 9-8-1)∣T (iter 0 j (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))):=by
 rw[show min m 9-8-1=0 by omega,pow_zero]
 exact one_dvd _
private theorem nnf5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)
  (hd:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))).totalDegree≤7)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 9-4-4)∣T (iter 0 j ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))):=by
 by_cases ho:7<j
 · rw[frOver hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤7:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (ndA4 α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))
   simpa only[map_add,map_nsmul] using (nni8 α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))
   simpa only[map_add,map_nsmul] using (nni9 α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))
   simpa only[map_add,map_nsmul] using (nnj0 α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))
   simpa only[map_add,map_nsmul] using (nnj1 α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))
   simpa only[map_add,map_nsmul] using (nnj2 α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))
   simpa only[map_add,map_nsmul] using (nnj3 α β hi h222 h0 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))))
   simpa only[map_add,map_nsmul] using (nnj4 α β hi h222 h0 h)
private theorem nnf6(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)
  (hd:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))).totalDegree≤3)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 9-7-1)∣T (iter 0 j (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))):=by
 by_cases ho:3<j
 · rw[frOver hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤3:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (ndA5 α β hi h222 h1 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))
   exact nnj5 α β hi h222 h1 h
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))
   exact nnj6 α β hi h222 h0 h
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))
   exact nnj7 α β hi h222 h0 h
private theorem nnf7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0)
  (hd:(pd 1 (pd 2 (pd 3 H))).totalDegree≤9)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 9-3-4)∣T (iter 0 j (pd 1 (pd 2 (pd 3 H)))):=by
 by_cases ho:9<j
 · rw[frOver hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤9:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (ndA6 α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 1 (pd 2 (pd 3 H))))
   exact nnj8 α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))
   exact nnj9 α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))
   exact nnk0 α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))
   exact nnk1 α β hi h222 h1 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))
   exact nnk2 α β hi h222 h1 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))
   exact nnk3 α β hi h222 h2 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))
   exact nnk4 α β hi h222 h2 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))
   exact nnk5 α β hi h222 h0 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))
   exact nnk6 α β hi h222 h0 h
private theorem nnf8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (hd:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))).totalDegree≤3)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 9-7-1)∣T (iter 0 j (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))):=by
 by_cases ho:3<j
 · rw[frOver hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤3:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (ndA7 α β hi h222 h1 h2 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))
   exact nnk7 α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))
   exact nnk8 α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 9-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))
   exact nnk9 α β hi h222 h
private theorem nnf9(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)
  (hd:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))).totalDegree≤5)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 9-6-1)∣T (iter 0 j (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))):=by
 by_cases ho:5<j
 · rw[frOver hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤5:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (ndA8 α β hi h222 h1 h3 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))
   exact nnl0 α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))
   exact nnl1 α β hi h222 h4 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))
   exact nnl2 α β hi h222 h4 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))
   exact nnl3 α β hi h222 h4 h
 · rw[Nat.sub_sub]
   change z^(min m 9-7)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))
   exact nnl4 α β hi h222 h4 h
private theorem nng0(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)(h5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0)
  (hd:(pd 1 (pd 1 (pd 1 (pd 3 H)))).totalDegree≤8)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 9-4-2)∣T (iter 0 j (pd 1 (pd 1 (pd 1 (pd 3 H))))):=by
 by_cases ho:8<j
 · rw[frOver hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤8:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (ndA9 α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 9-6)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))
   exact nnl5 α β hi h222 h3 h
 · rw[Nat.sub_sub]
   change z^(min m 9-6)∣T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))
   exact nnl6 α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))
   exact nnl7 α β hi h222 h5 h
 · rw[Nat.sub_sub]
   change z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))
   exact nnl8 α β hi h222 h5 h
 · rw[Nat.sub_sub]
   change z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))
   exact nnl9 α β hi h222 h4 h
 · rw[Nat.sub_sub]
   change z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))
   exact nnm0 α β hi h222 h4 h
 · rw[Nat.sub_sub]
   change z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))
   exact nnm1 α β hi h222 h4 h
 · rw[Nat.sub_sub]
   change z^(min m 9-6)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))
   exact nnm2 α β hi h222 h4 h
private theorem nnr7(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0)(h5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0)(h6:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
  (h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(Aster71.Odd.frontDue m j)∣T (iter 0 j (pd 3 (pd 3 H))):=by
 unfold Aster71.Odd.frontDue
 interval_cases j
 · have h₁:=(frPower (frPower (nng9 α β hi h222 h) (nng8 α β hi h222 h)) (nng7 α β hi h222 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(frPower (frPower (nnh2 α β hi h222 h) (nnh1 α β hi h222 h)) (nnh0 α β hi h222 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(frPower (frPower (nnh5 α β hi h222 h) (nnh4 α β hi h222 h)) (nnh3 α β hi h222 h6 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(frPower (frPower (nnh8 α β hi h222 h) (nnh7 α β hi h222 h6 h1 h3 h)) (nnh6 α β hi h222 h6 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(frPower (nni0 α β hi h222 h6 h1 h3 h) (nnh9 α β hi h222 h6 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(frPower (nni2 α β hi h222 h5 h1 h3 h) (nni1 α β hi h222 h5 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(frPower (nni4 α β hi h222 h) (nni3 α β hi h222 h5 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(nni5 α β hi h222 h4 h)
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(nni6 α β hi h222 h4 h)
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · rw[show max (min m 9-2-9) ((2*min m 9+2-2*9)/3)=0 by omega,pow_zero]
   exact one_dvd _
 · rw[show max (min m 9-2-10) ((2*min m 9+2-2*10)/3)=0 by omega,pow_zero]
   exact one_dvd _
theorem nnf2{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
  (g:Odd.Samples pin msg (131071+δ) 178295)
  (hu:Raw.index H=6)(hb:H.totalDegree≤12)
  (hpair:Bevel.topPair H≤2)(he:Clipped.endWeight H=2)
  (hp:∀i,lineX (pin i)^(μ i)∣tube (pin i) (msg i) H)
  (hD:δ≤952)
  (take:∀(F:Form k)(n:ℕ),FrStep H F 12 n 0→F.totalDegree≤10 →
   F≠0→ ∀(κ e:ℕ),e≤9-κ →
    (∀i,lineX (pin i)^(min (μ i) 9-κ)∣tube (pin i) (msg i) F) →
    (∀i, ∀j≤10,lineX (pin i)^(min (μ i) 9-κ-e)∣tube (pin i) (msg i) (iter 0 j F)) →
    (9-κ)*178295+(9-κ-e)*83849+n*(131071+δ) ≤
     (∑i,(9-μ i))+altitude (131071+δ) H):
  1605740≤(∑i,(9-μ i))+altitude (131071+δ) H+12*(952-δ):=by
 by_contra! fail
 have h222:=frNoTriple hpair
 have h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))=0:=by
  by_contra hn
  have hs:FrStep H (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))) 12 11 0:=
   ((((((((((((FrStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)
  have hcost:=take _ _ hs (hs.size.trans Dp) hn 8 1 Dp
   (fun i=>nni7 _ _ hu.le h222 (hp i))
   (fun i=>nnf4 _ _ hu.le h222 hs.size (hp i))
  omega
 have h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))=0:=by
  by_contra hn
  have hs:FrStep H ((pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))+(8•(pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H))))))+(8•(pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))+(24•(pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))) 12 5 0:=
   (((((((((FrStep.start hu hb).step 2).step 1).step 1).step 1).step 1).add (((((((FrStep.start hu hb).step 2).step 2).step 1).step 1).step 0).scale 8)).add (((((((FrStep.start hu hb).step 3).step 1).step 1).step 1).step 0).scale 8)).add (((((((FrStep.start hu hb).step 3).step 2).step 1).step 0).step 0).scale 24))
  have hcost:=take _ _ hs (hs.size.trans Dp) hn 4 4 Dp
   (fun i=>ndA4 _ _ hu.le h222 (hp i))
   (fun i=>nnf5 _ _ hu.le h222 h0 hs.size (hp i))
  omega
 have h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))=0:=by
  by_contra hn
  have hs:FrStep H (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))) 12 9 0:=
   ((((((((((FrStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0)
  have hcost:=take _ _ hs (hs.size.trans Dp) hn 7 1 Dp
   (fun i=>ndA5 _ _ hu.le h222 h1 (hp i))
   (fun i=>nnf6 _ _ hu.le h222 h0 h1 hs.size (hp i))
  omega
 have h3:(pd 1 (pd 2 (pd 3 H)))=0:=by
  by_contra hn
  have hs:FrStep H (pd 1 (pd 2 (pd 3 H))) 12 3 0:=
   ((((FrStep.start hu hb).step 3).step 2).step 1)
  have hcost:=take _ _ hs (hs.size.trans Dp) hn 3 4 Dp
   (fun i=>ndA6 _ _ hu.le h222 (hp i))
   (fun i=>nnf7 _ _ hu.le h222 h0 h1 h2 hs.size (hp i))
  omega
 have h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))=0:=by
  by_contra hn
  have hs:FrStep H (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))) 12 9 0:=
   ((((((((((FrStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0)
  have hcost:=take _ _ hs (hs.size.trans Dp) hn 7 1 Dp
   (fun i=>ndA7 _ _ hu.le h222 h1 h2 (hp i))
   (fun i=>nnf8 _ _ hu.le h222 h0 h1 h2 h3 hs.size (hp i))
  omega
 have h5:(pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))=0:=by
  by_contra hn
  have hs:FrStep H (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))) 12 7 0:=
   ((((((((FrStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0)
  have hcost:=take _ _ hs (hs.size.trans Dp) hn 6 1 Dp
   (fun i=>ndA8 _ _ hu.le h222 h1 h3 (hp i))
   (fun i=>nnf9 _ _ hu.le h222 h0 h1 h2 h3 h4 hs.size (hp i))
  omega
 have h6:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0:=by
  by_contra hn
  have hs:FrStep H (pd 1 (pd 1 (pd 1 (pd 3 H)))) 12 4 0:=
   (((((FrStep.start hu hb).step 3).step 1).step 1).step 1)
  have hcost:=take _ _ hs (hs.size.trans Dp) hn 4 2 Dp
   (fun i=>ndA9 _ _ hu.le h222 (hp i))
   (fun i=>nng0 _ _ hu.le h222 h0 h1 h2 h3 h4 h5 hs.size (hp i))
  omega
 have hne:=frNonzero hu he (hb.trans Dp)
 let x:Shape:=Finsupp.equivFunOnFinite.symm ![0,0,0,2]
 have hx:ord x=6:=by rw[ord_eq];rfl
 have hl:x.degree=2:=by rw[deg_eq];rfl
 have hc:cut x H=(pd 3 (pd 3 H)):=rfl
 have hn:cut x H≠0:=hc.symm ▸ hne
 have hmax (y:Shape) (hy:y∈H.support) (_:ord y=6):
   y.degree≤10+x.degree:=by
  rw[hl]
  exact(le_totalDegree hy).trans hb
 obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+δ)
 rw[hl] at hm
 have hv (i:ι) (j:ℕ) (hj:j≤10):
   lineX (pin i)^(Odd.frontDue (μ i) j) ∣
    tube (pin i) (msg i) (iter 0 j (cut x H)):=by
  rw[hc]
  exact nnr7 _ _ hu.le h222 h0 h1 h2 h3 h4 h5 h6 (hp i) j hj
 have hcost:=Odd.barrier g (by omega) Odd.frontRatePaid hn' hr Odd.frontCover
  (μ:=μ) (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
 change 222874828800+163500*((131071+δ)*(10+2))≤215903385000 +
  163500*(altitude (131071+δ) H)+100000*∑i,(9-μ i) at hcost
 omega
private theorem nng1(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)
  (hd:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))).totalDegree≤1)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 10-9-1)∣T (iter 0 j (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))):=by
 rw[show min m 10-9-1=0 by omega,pow_zero]
 exact one_dvd _
private theorem nng2(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)
  (hd:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))).totalDegree≤7)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 10-5-4)∣T (iter 0 j ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))):=by
 by_cases ho:7<j
 · rw[frOver hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤7:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (ndB0 α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))
   simpa only[map_add,map_nsmul] using (nno5 α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))
   simpa only[map_add,map_nsmul] using (nno6 α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))
   simpa only[map_add,map_nsmul] using (nno7 α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))
   simpa only[map_add,map_nsmul] using (nno8 α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))
   simpa only[map_add,map_nsmul] using (nno9 α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))))
   simpa only[map_add,map_nsmul] using (nnp0 α β hi h222 h0 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))))
   simpa only[map_add,map_nsmul] using (nnp1 α β hi h222 h0 h)
private theorem nng3(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)
  (hd:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))).totalDegree≤3)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 10-8-1)∣T (iter 0 j (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))):=by
 by_cases ho:3<j
 · rw[frOver hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤3:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (ndB1 α β hi h222 h1 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))
   exact nnp2 α β hi h222 h1 h
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))
   exact nnp3 α β hi h222 h0 h
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))
   exact nnp4 α β hi h222 h0 h
private theorem nng4(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0)
  (hd:(pd 1 (pd 2 (pd 3 H))).totalDegree≤10)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 10-3-5)∣T (iter 0 j (pd 1 (pd 2 (pd 3 H)))):=by
 by_cases ho:10<j
 · rw[frOver hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤10:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (ndB2 α β hi h222 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 1 (pd 2 (pd 3 H))))
   exact nnp5 α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))
   exact nnp7 α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))
   exact nnp8 α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))
   exact nnp9 α β hi h222 h1 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))
   exact nnq0 α β hi h222 h1 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))
   exact nnq1 α β hi h222 h1 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))
   exact nnq2 α β hi h222 h2 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))
   exact nnq3 α β hi h222 h2 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))
   exact nnq4 α β hi h222 h0 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))))
   exact nnp6 α β hi h222 h0 h
private theorem nng5(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)
  (hd:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))).totalDegree≤3)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 10-8-1)∣T (iter 0 j (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))):=by
 by_cases ho:3<j
 · rw[frOver hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤3:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (ndB3 α β hi h222 h1 h2 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))
   exact nnq5 α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))
   exact nnq6 α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 10-9)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))))
   exact nnq7 α β hi h222 h
private theorem nng6(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0)
  (hd:(pd 1 (pd 1 (pd 1 (pd 3 H)))).totalDegree≤9)(h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(min m 10-4-4)∣T (iter 0 j (pd 1 (pd 1 (pd 1 (pd 3 H))))):=by
 by_cases ho:9<j
 · rw[frOver hd ho,map_zero]
   exact dvd_zero _
 have hj':j≤9:=by omega
 interval_cases j
 · exact(pow_dvd_pow _ (Nat.sub_le ..)).trans (ndB4 α β hi h222 h3 h)
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))
   exact nnq8 α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))
   exact nnq9 α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))
   exact nnr0 α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))
   exact nnr1 α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))
   exact nnr2 α β hi h222 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))
   exact nnr3 α β hi h222 h4 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))
   exact nnr4 α β hi h222 h4 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))))
   exact nnr5 α β hi h222 h4 h
 · rw[Nat.sub_sub]
   change z^(min m 10-8)∣T (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))))))
   exact nnr6 α β hi h222 h4 h
private theorem nnr8(hi:Raw.index H≤6)(h222:(pd 2 (pd 2 (pd 2 H)))=0)(h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0)(h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0)(h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0)(h3:(pd 1 (pd 2 (pd 3 H)))=0)(h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0)(h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0)
  (h:z^m∣T H)(j:ℕ)(hj:j≤10):
  z^(Aster71.Odd.frontDue (m-1) j)∣T (iter 0 j (pd 0 (pd 3 (pd 3 H)))):=by
 unfold Aster71.Odd.frontDue
 interval_cases j
 · have h₁:=(frPower (frPower (nnm3 α β hi h222 h) (nnm5 α β hi h222 h)) (nnm4 α β hi h222 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(frPower (frPower (nnm6 α β hi h222 h) (nnm8 α β hi h222 h)) (nnm7 α β hi h222 h5 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(frPower (frPower (nnm9 α β hi h222 h) (nnn1 α β hi h222 h5 h3 h)) (nnn0 α β hi h222 h5 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(frPower (frPower (nnn2 α β hi h222 h) (nnn4 α β hi h222 h5 h3 h1 h)) (nnn3 α β hi h222 h5 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(frPower (nnn5 α β hi h222 h5 h1 h3 h) (nnn6 α β hi h222 h5 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(frPower (nnn7 α β hi h222 h5 h1 h3 h) (nnn8 α β hi h222 h5 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(frPower (nnn9 α β hi h222 h) (nno0 α β hi h222 h5 h))
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(nno1 α β hi h222 h4 h)
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · have h₁:=(nno2 α β hi h222 h4 h)
   exact(pow_dvd_pow _ (by omega)).trans h₁
 · rw[show max (min (m-1) 9-2-9) ((2*min (m-1) 9+2-2*9)/3)=0 by omega,pow_zero]
   exact one_dvd _
 · rw[show max (min (m-1) 9-2-10) ((2*min (m-1) 9+2-2*10)/3)=0 by omega,pow_zero]
   exact one_dvd _
theorem nnf3{ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}{δ:ℕ}
  (g:Odd.Samples pin msg (131071+δ) 178295)
  (hu:Raw.index H=6)(hb:H.totalDegree≤13)
  (hpair:Bevel.topPair H≤2)(he:Clipped.endWeight H=2)
  (hp:∀i,lineX (pin i)^(μ i)∣tube (pin i) (msg i) H)
  (hD:δ≤952)
  (take:∀(F:Form k)(n:ℕ),FrStep H F 13 n 0→F.totalDegree≤10 →
   F≠0→ ∀(κ e:ℕ),e≤10-κ →
    (∀i,lineX (pin i)^(min (μ i) 10-κ)∣tube (pin i) (msg i) F) →
    (∀i, ∀j≤10,lineX (pin i)^(min (μ i) 10-κ-e)∣tube (pin i) (msg i) (iter 0 j F)) →
    (10-κ)*178295+(10-κ-e)*83849+n*(131071+δ) ≤
     (∑i,(10-μ i))+altitude (131071+δ) H):
  1758740≤(∑i,(10-μ i))+altitude (131071+δ) H+13*(952-δ):=by
 by_contra! fail
 have h222:=frNoTriple hpair
 have h0:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))))=0:=by
  by_contra hn
  have hs:FrStep H (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))))) 13 12 0:=
   (((((((((((((FrStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0).step 0)
  have hcost:=take _ _ hs (hs.size.trans Dp) hn 9 1 Dp
   (fun i=>nno4 _ _ hu.le h222 (hp i))
   (fun i=>nng1 _ _ hu.le h222 hs.size (hp i))
  omega
 have h1:((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))=0:=by
  by_contra hn
  have hs:FrStep H ((pd 1 (pd 1 (pd 1 (pd 1 (pd 1 (pd 1 H))))))+(45•(pd 0 (pd 1 (pd 1 (pd 1 (pd 1 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 2 (pd 2 H)))))))+(180•(pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))+(360•(pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))) 13 6 0:=
   (((((((((((FrStep.start hu hb).step 1).step 1).step 1).step 1).step 1).step 1).add ((((((((FrStep.start hu hb).step 2).step 1).step 1).step 1).step 1).step 0).scale 45)).add ((((((((FrStep.start hu hb).step 2).step 2).step 1).step 1).step 0).step 0).scale 180)).add ((((((((FrStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).scale 180)).add ((((((((FrStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).scale 360))
  have hcost:=take _ _ hs (hs.size.trans Dp) hn 5 4 Dp
   (fun i=>ndB0 _ _ hu.le h222 (hp i))
   (fun i=>nng2 _ _ hu.le h222 h0 hs.size (hp i))
  omega
 have h2:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H))))))))))=0:=by
  by_contra hn
  have hs:FrStep H (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 2 (pd 3 H)))))))))) 13 10 0:=
   (((((((((((FrStep.start hu hb).step 3).step 2).step 1).step 0).step 0).step 0).step 0).step 0).step 0).step 0)
  have hcost:=take _ _ hs (hs.size.trans Dp) hn 8 1 Dp
   (fun i=>ndB1 _ _ hu.le h222 h1 (hp i))
   (fun i=>nng3 _ _ hu.le h222 h0 h1 hs.size (hp i))
  omega
 have h3:(pd 1 (pd 2 (pd 3 H)))=0:=by
  by_contra hn
  have hs:FrStep H (pd 1 (pd 2 (pd 3 H))) 13 3 0:=
   ((((FrStep.start hu hb).step 3).step 2).step 1)
  have hcost:=take _ _ hs (hs.size.trans Dp) hn 3 5 Dp
   (fun i=>ndB2 _ _ hu.le h222 (hp i))
   (fun i=>nng4 _ _ hu.le h222 h0 h1 h2 hs.size (hp i))
  omega
 have h4:(pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H))))))))))=0:=by
  by_contra hn
  have hs:FrStep H (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 0 (pd 1 (pd 1 (pd 1 (pd 3 H)))))))))) 13 10 0:=
   (((((((((((FrStep.start hu hb).step 3).step 1).step 1).step 1).step 0).step 0).step 0).step 0).step 0).step 0)
  have hcost:=take _ _ hs (hs.size.trans Dp) hn 8 1 Dp
   (fun i=>ndB3 _ _ hu.le h222 h1 h2 (hp i))
   (fun i=>nng5 _ _ hu.le h222 h0 h1 h2 h3 hs.size (hp i))
  omega
 have h5:(pd 1 (pd 1 (pd 1 (pd 3 H))))=0:=by
  by_contra hn
  have hs:FrStep H (pd 1 (pd 1 (pd 1 (pd 3 H)))) 13 4 0:=
   (((((FrStep.start hu hb).step 3).step 1).step 1).step 1)
  have hcost:=take _ _ hs (hs.size.trans Dp) hn 4 4 Dp
   (fun i=>ndB4 _ _ hu.le h222 h3 (hp i))
   (fun i=>nng6 _ _ hu.le h222 h0 h1 h2 h3 h4 hs.size (hp i))
  omega
 have hne:=frNonzero hu he (hb.trans Dp)
 have hne':pd 0 (pd 3 (pd 3 H))≠0:=by
  intro hz
  have hs:FrStep H (pd 3 (pd 3 H)) 13 2 0:=((FrStep.start hu hb).step 3).step 3
  have hd:=frFlat hs.index hs.size hz
  have hdrop:=fun i=>nno3 _ _ hu.le h222 (hp i)
  have hcost:=take _ _ hs (hd.trans Dp) hne 2 0 Dp
   hdrop (fun i j hj=>by
    by_cases hj0:j=0
    · subst j
      simpa only[iter_zero,Nat.sub_zero] using hdrop i
    rw[frOver hd (by omega),map_zero]
    exact dvd_zero _)
  omega
 let x:Shape:=Finsupp.equivFunOnFinite.symm ![1,0,0,2]
 have hx:ord x=6:=by rw[ord_eq];rfl
 have hl:x.degree=3:=by rw[deg_eq];rfl
 have hc:cut x H=(pd 0 (pd 3 (pd 3 H))):=rfl
 have hn:cut x H≠0:=hc.symm ▸ hne'
 have hmax (y:Shape) (hy:y∈H.support) (_:ord y=6):
   y.degree≤10+x.degree:=by
  rw[hl]
  exact(le_totalDegree hy).trans hb
 obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+δ)
 rw[hl] at hm
 have hv (i:ι) (j:ℕ) (hj:j≤10):
   lineX (pin i)^(Odd.frontDue (μ i-1) j) ∣
    tube (pin i) (msg i) (iter 0 j (cut x H)):=by
  rw[hc]
  exact nnr8 _ _ hu.le h222 h0 h1 h2 h3 h4 h5 (hp i) j hj
 have hcost:=Odd.barrier g (by omega) Odd.frontRatePaid hn' hr Odd.nns1
  (μ:=μ) (fun i j hj=>mapCut hp' (by omega) (hv i j hj)) hm
 change 222874828800+163500*((131071+δ)*(10+3))≤215903385000 +
  163500*(altitude (131071+δ) H)+100000*∑i,(10-μ i) at hcost
 omega
end LineEight
end Triple
end Aster71.Contact
end
section FrontBounds
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
open Bevel
variable{F G:Form k}
open Contact.Triple.LineEight
theorem Trace.quadTwelve(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (hb:H.totalDegree≤12)(hpair:Bevel.topPair H≤2)
  (hs:Bevel.topSlope H≤15)(he:Clipped.endWeight H=2)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hD:D.natDegree≤952):
  1605740≤(∑i,(9-μ i))+altitude (131071+D.natDegree) H+12*(952-D.natDegree):=by
 refine nnf2 τ.oddSamples hu hb hpair he (μ:=μ) (fun i=>(hp i).divides) hD ?_
 intro F n hf hd hn κ e he' hdrop hextra
 have hbase:QBase H F n:=by
  refine⟨full_box.mpr ⟨hd,hf.index⟩,?_⟩
  intro P d hP hne
  exact(Nat.add_le_add_right (read_degree hP F) _).trans (hf.height d hn)
 exact τ.collectWide g hh hu hbase hn 9 κ e he' (μ:=μ) hdrop hextra
theorem Trace.quadThirteen(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (hb:H.totalDegree≤13)(hpair:Bevel.topPair H≤2)
  (hs:Bevel.topSlope H≤16)(he:Clipped.endWeight H=2)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hD:D.natDegree≤952):
  1758740≤(∑i,(10-μ i))+altitude (131071+D.natDegree) H+13*(952-D.natDegree):=by
 refine nnf3 τ.oddSamples hu hb hpair he (μ:=μ) (fun i=>(hp i).divides) hD ?_
 intro F n hf hd hn κ e he' hdrop hextra
 have hbase:QBase H F n:=by
  refine⟨full_box.mpr ⟨hd,hf.index⟩,?_⟩
  intro P d hP hne
  exact(Nat.add_le_add_right (read_degree hP F) _).trans (hf.height d hn)
 exact τ.collectWide g hh hu hbase hn 10 κ e he' (μ:=μ) hdrop hextra
end Aster71.Swell
end
end FrontBounds
-- end weight-six quadratic reserves
end
section
set_option Elab.async false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.all false
/- Height 952. Quadratic degree eleven, nine-contact reserve. -/
section NineScalar
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 36000
noncomputable section
namespace Aster71.Odd
namespace M9
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{d n i j r t:ℕ}{F G P Q W:k[X][X]}
 {ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}{w:Rate}{α β:k}
def due(m j:ℕ):ℕ:=max (min m 9-2-j) ((min m 9+1-j)/2)
def rate0:Rate:=⟨300000,0,0,600000,
 fun i=>([0,64767000000,143410200000,222053400000,300696600000,379339800000,457983000000,536626200000,615269400000,693912600000][i]?).getD 0,
 fun j i=>((if j=3 then [0,64767000000,143410200000,222053400000,286820400000,379339800000,444106800000,536626200000,615269400000,693912600000] else if j=4 then [0,64767000000,143410200000,208177200000,300696600000,379339800000,444106800000,536626200000,615269400000,693912600000] else [0,64767000000,143410200000,208177200000,286820400000,379339800000,457983000000,536626200000,615269400000,693912600000])[i]?).getD 0,
 713075400000⟩
def rate0Rows:List Row:=[
  ⟨0,0,300000⟩,
  ⟨300000,0,300000⟩,
  ⟨600000,0,300000⟩,
  ⟨900000,0,300000⟩,
  ⟨1200000,0,300000⟩,
  ⟨1500000,0,300000⟩,
  ⟨1800000,0,300000⟩,
  ⟨2100000,0,300000⟩,
  ⟨2400000,0,300000⟩]
theorem rate0Paid:Paid rate0 9 178295 132023:=
 checked (rows:=rate0Rows) (by decide+kernel)
theorem cover0:Covers due rate0 300000 9 2700000:=by
 intro m i j r a q p hi hj hr
 unfold due at hi hj hr
 change 2700000≤300000*(2*q+j)+0*(a+i)+0*(3*p+2*r)+300000*(9-m)
 omega
def rate3:Rate:=⟨112500,187500,0,412500,
 fun i=>([0,64767000000,121510825000,184832025000,250010125000,308916733522,364826175000,428549124240,489095500000,547587945624][i]?).getD 0,
 fun j i=>((if j=3 then [0,64767000000,129534000000,194301000000,259068000000,323835000000,388602000000,453369000000,518136000000,582903000000] else if j=4 then [0,64767000000,129534000000,194301000000,259068000000,323835000000,388602000000,453369000000,518136000000,582903000000] else [0,64767000000,129534000000,194301000000,259068000000,323835000000,388602000000,453369000000,518136000000,582903000000])[i]?).getD 0,
 582903000000⟩
def rate3Rows:List Row:=[
  ⟨0,0,300000⟩,
  ⟨325000,137500,0⟩,
  ⟨475000,62500,50000⟩,
  ⟨600000,50000,62500⟩,
  ⟨716668,45833,3⟩,
  ⟨825000,37500,0⟩,
  ⟨963470,31730,10⟩,
  ⟨1090000,27500,0⟩,
  ⟨1208844,24264,12⟩]
theorem rate3Paid:Paid rate3 9 178295 132023:=
 checked (rows:=rate3Rows) (by decide+kernel)
theorem cover3:Covers due rate3 300000 9 2325000:=by
 intro m i j r a q p hi hj hr
 unfold due at hi hj hr
 change 2325000≤112500*(2*q+j)+187500*(a+i)+0*(3*p+2*r)+300000*(9-m)
 omega
def rate11:Rate:=⟨120000,120000,30000,450000,
 fun i=>([0,64767000000,118258500000,192276300000,258106000000,315551800000,382752450000,446059924620,504961200000,571797868100][i]?).getD 0,
 fun j i=>((if j=3 then [0,64767000000,129534000000,194301000000,259068000000,323835000000,388602000000,453369000000,518136000000,582903000000] else if j=4 then [0,64767000000,129534000000,194301000000,259068000000,323835000000,388602000000,453369000000,518136000000,582903000000] else [0,64767000000,129534000000,194301000000,259068000000,323835000000,388602000000,453369000000,518136000000,582903000000])[i]?).getD 0,
 582903000000⟩
def nw06:List Row:=[
  ⟨0,0,300000⟩,
  ⟨300000,150000,0⟩,
  ⟨500000,50000,100000⟩,
  ⟨600000,50000,100000⟩,
  ⟨700000,50000,0⟩,
  ⟨862500,37500,37500⟩,
  ⟨969235,34615,5⟩,
  ⟨1080000,30000,0⟩,
  ⟨1221190,26470,10⟩]
theorem nan2:Paid rate11 9 178295 132023:=
 checked (rows:=nw06) (by decide+kernel)
theorem nk1A:Covers due rate11 300000 9 2400000:=by
 intro m i j r a q p hi hj hr
 unfold due at hi hj hr
 change 2400000≤120000*(2*q+j)+120000*(a+i)+30000*(3*p+2*r)+300000*(9-m)
 omega
end M9
end Aster71.Odd
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 36000
noncomputable section
namespace Aster71.Odd
namespace M9
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{d n i j r t:ℕ}{F G P Q W:k[X][X]}
 {ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}{w:Rate}{α β:k}
variable{L B R S:ℕ}
structure Data(pin msg:ι→k) (μ:ι→ℕ) (d L:ℕ) (F:k[X][X]):Prop where
 nz:F≠0
 size:F.natDegree≤9
 dueAt:∀i j,j≤9→(Polynomial.X-C (pin i))^(due (μ i) j)∣(taylor (C (msg i)) F).coeff j
 mass:height d F+d*2≤L
def Goal(μ:ι→ℕ)(d L:ℕ):Prop:=
 1586300≤(∑i,(9-μ i))+(L+(500*(L-1538000)+999)/1000)+22*(132023-d)
def Tally(pin msg:ι→k)(d:ℕ)(w:Rate)(F:k[X][X])(B:ℕ):Prop:=
 ∃i,Entry pin msg d w F i∧i+w.tax*(132023*(9-F.natDegree))≤B
theorem Data.quota(a:Data pin msg μ d L F)(g:Samples pin msg d 178295)(hd:d≤132023)
  (h:Covers due w 300000 9 S)(hf:Tally pin msg d w F B):
  262144*S+w.tax*(d*11)≤B+w.tax*L+300000*∑i,(9-μ i):=by
 obtain⟨i,he,hc⟩:=hf
 have hu:=Nat.mul_le_mul_left w.tax (Nat.mul_le_mul_right (9-F.natDegree) hd)
 have hs:d*F.natDegree+d*(9-F.natDegree)=d*9:=by rw[←Nat.mul_add,Nat.add_sub_of_le a.size]
 unfold Entry at he
 have ha:=sum_le_sum fun i (_:i∈univ)=>paid_at a.nz a.size h (a.dueAt i)
 simp only[sum_const,card_univ,g.size,smul_eq_mul,sum_add_distrib,←mul_sum] at ha
 have hb:=Nat.mul_le_mul_left w.tax a.mass
 rw[Nat.mul_add] at hb
 rw[show d*11=d*9+d*2 by omega,←hs,Nat.mul_add,Nat.mul_add]
 omega
def Ticket(w:Rate)(ban us:List ℕ)(R base B:ℕ):Bool:=
 (List.range (R+1)).all fun t=>
  decide (base+us[t]?.getD 0+w.tax*(132023*(R-t))≤B) &&
  (List.range (R+1)).all fun i=>
   decide (0< i→i+t≤R→i∉ban →
    w.one i+us[t]?.getD 0≤us[i+t]?.getD 0)
variable[CharP k 2130706433]
variable{ban us:List ℕ}{base:ℕ}
theorem residue(g:Samples pin msg d 178295)(hd:d≤132023)(hw:Paid w 9 178295 132023)
  (hf:F≠0)(h:F.natDegree≤R)(hr:R≤9)
  (ht:Ticket w ban us R base B=true)
  (hs:∀P:k[X][X],Irreducible P→ P∣F→ P.natDegree∉ban):
  Entry pin msg d w F (us[F.natDegree]?.getD 0):=by
 induction F using WfDvdMonoid.induction_on_irreducible with
 | zero=>contradiction
 | unit u hu=>exact entry_zero g hw hf (natDegree_eq_zero_of_isUnit hu) _
 | mul G P hg hp ih=>
  have he:=natDegree_mul hp.ne_zero hg
  rw[he] at h ⊢
  have hh:=ih hg (by omega) (fun rowX hx hxg=>hs rowX hx (dvd_mul_of_dvd_right hxg _))
  by_cases hz:P.natDegree=0
  · exact Entry.mul hp.ne_zero hg (entry_zero g hw hp.ne_zero hz 0) hh (by simp[hz])
  have hc:=regular_prime hp (by omega) (by omega)
  have h₁:=entry_regular g hd hw hc (by omega) (by omega)
  have hl:=(Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp ht G.natDegree
   (List.mem_range.mpr (by omega)))).2
  have hu:=of_decide_eq_true (List.all_eq_true.mp hl P.natDegree (List.mem_range.mpr (by omega)))
  exact Entry.mul hp.ne_zero hg h₁ hh (hu (by omega) h (hs P hp (dvd_mul_right ..)))
theorem settle(ht:Ticket w ban us R base B=true)
  (h:G.natDegree≤R)(hF:F.natDegree=(9-R)+G.natDegree)(hr:R≤9)
  (he:Entry pin msg d w F (base+us[G.natDegree]?.getD 0)):
  Tally pin msg d w F B:=by
 refine⟨_,he,?_⟩
 rw[show 9-F.natDegree=R-G.natDegree by omega]
 exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp ht G.natDegree
   (List.mem_range.mpr (by omega)))).1
end M9
end Aster71.Odd
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 36000
noncomputable section
namespace Aster71.Odd
namespace M9
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{d n i j r t:ℕ}{F G P Q W:k[X][X]}
 {ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}{w:Rate}{α β:k}
variable{L B R S:ℕ}
variable[CharP k 2130706433]
theorem distinct(hp:Irreducible F)(hq:Irreducible G)
  (hf:0<F.natDegree)(hg:0<G.natDegree)(hu:F.natDegree+G.natDegree≤10)
  (he:¬ F∣G):Regular (F*G):=by
 obtain⟨hf₁,hf₂⟩:=regular_prime hp hf (by omega)
 obtain⟨hg₁,hg₂⟩:=regular_prime hq hg (by omega)
 refine⟨hf₁.mul hg₁,?_⟩
 rw[Polynomial.map_mul]
 apply hf₂.mul hg₂
 apply(base_irreducible hp hf.ne').coprime_iff_not_dvd.mpr
 exact fun h=>he (hf₁.dvd_of_fraction_map_dvd_fraction_map h)
theorem q_le(α β:k)(hg:G≠0)(h:F∣G):
  tag α β 2 1 F≤tag α β 2 1 G:=by
 obtain⟨P,rfl⟩:=h
 rw[tag_mul _ _ _ _ (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
 omega
theorem q_eq(α β:k)(hp:Irreducible F)(hq:Irreducible G)(h:F∣G):
  tag α β 2 1 F=tag α β 2 1 G:=
 le_antisymm (q_le α β hq.ne_zero h) (q_le α β hp.ne_zero (hp.associated_of_dvd hq h).symm.dvd)
def total(pin msg:ι→k)(F:k[X][X]):= ∑i,tag (pin i) (msg i) 2 1 F
theorem total_mul(pin msg:ι→k)(hf:F≠0)(hg:G≠0):
  total pin msg (F*G)=total pin msg F+total pin msg G:=by
 simp only[total,tag_mul _ _ _ _ hf hg,sum_add_distrib]
theorem total0(g:Samples pin msg d 178295)(hf:F≠0)(h:F.natDegree=0):
  total pin msg F≤2*height d F:=by
 have he:=eq_C_of_natDegree_eq_zero h
 have h₀:F.coeff 0≠0:=by intro hz;exact hf (he.trans (by rw[hz,map_zero]))
 have hm:=g.roots _ (fun i=>rootMultiplicity (pin i) (F.coeff 0)) h₀ (fun i=>pow_rootMultiplicity_dvd _ _)
 rw[he,height_C _ h₀]
 simp only[total,tag_C _ _ _ _ h₀,←mul_sum]
 exact Nat.mul_le_mul_left 2 hm
theorem totalI(g:Samples pin msg d 178295)(hp:Irreducible P)
  (h:P.natDegree=n+1)(hn:n<10):
  total pin msg P+d*(n+1)+178295≤(n+1)*262144+d+height d P:=by
 have h₀:=height_floor d hp.ne_zero
 rw[h] at h₀
 have ha:=pencil_bound g h (scalar hn) (Nat.add_sub_of_le h₀).symm
 have hb:∀i,tag (pin i) (msg i) 2 1 P≤n+full n P (pin i) (msg i):=by
  intro i
  have hu:=tag_bound (pin i) (msg i) 2 1 (hp.isPrimitive (by omega))
  rw[one_mul] at hu
  unfold full
  split<;>omega
 have hl:=sum_le_sum fun i (_:i∈univ)=>hb i
 simp only[sum_const,card_univ,g.size,smul_eq_mul,sum_add_distrib] at hl
 unfold total
 omega
variable{P₁ P₂ P₃ Q₁ Q₂:k[X][X]}
theorem parity(g:Samples pin msg d 178295)(hd:d≤132023)
  (p₁:Irreducible P₁)(p₂:Irreducible P₂)(p₃:Irreducible P₃)
  (q₁:Irreducible Q₁)(q₂:Irreducible Q₂)
  (hp₁:P₁.natDegree=1)(hp₂:P₂.natDegree=1)(hp₃:P₃.natDegree=1)
  (hq₁:Q₁.natDegree=3)(hq₂:Q₂.natDegree=3)
  (hp:P₁∣P₂)(hp':P₁∣P₃)(hq:Q₁∣Q₂)
  (hg:G≠0)(hz:G.natDegree=0)
  (a:Data pin msg μ d L (P₁*(P₂*(P₃*(Q₁*(Q₂*G))))) ):
  Goal μ d L:=by
 have e:=eq_C_of_natDegree_eq_zero hz
 have h₀:G.coeff 0≠0:=by intro h;exact hg (e.trans (by rw[h,map_zero]))
 have n₂:=mul_ne_zero q₂.ne_zero hg
 have n₁:=mul_ne_zero q₁.ne_zero n₂
 have m₃:=mul_ne_zero p₃.ne_zero n₁
 have m₂:=mul_ne_zero p₂.ne_zero m₃
 have localBound:∀i,10≤tag (pin i) (msg i) 2 1 (P₁*(P₂*(P₃*(Q₁*(Q₂*G))))) +
   tag (pin i) (msg i) 2 1 P₁+2*(9-μ i):=by
  intro i
  have ht:=paid_at a.nz a.size cover0 (a.dueAt i)
  have hm:9≤tag (pin i) (msg i) 2 1 (P₁*(P₂*(P₃*(Q₁*(Q₂*G)))))+(9-μ i):=by
   simp only[Rate.cost,Rate.value,rate0,zero_mul,add_zero] at ht
   omega
  rw[tag_mul _ _ _ _ p₁.ne_zero m₂,tag_mul _ _ _ _ p₂.ne_zero m₃,tag_mul _ _ _ _ p₃.ne_zero n₁,
   tag_mul _ _ _ _ q₁.ne_zero n₂,tag_mul _ _ _ _ q₂.ne_zero hg,←q_eq _ _ p₁ p₂ hp,
   ←q_eq _ _ p₁ p₃ hp',←q_eq _ _ q₁ q₂ hq,e,tag_C _ _ _ _ h₀] at hm ⊢
  omega
 have hb:=sum_le_sum fun i (_:i∈univ)=>localBound i
 simp only[sum_const,card_univ,g.size,smul_eq_mul,sum_add_distrib,←mul_sum] at hb
 change 262144*10≤total pin msg (P₁*(P₂*(P₃*(Q₁*(Q₂*G))))) +
   total pin msg P₁+2*∑i,(9-μ i) at hb
 rw[total_mul _ _ p₁.ne_zero m₂,total_mul _ _ p₂.ne_zero m₃,total_mul _ _ p₃.ne_zero n₁,
  total_mul _ _ q₁.ne_zero n₂,total_mul _ _ q₂.ne_zero hg] at hb
 have ha:=a.mass
 rw[height_mul _ p₁.ne_zero m₂,height_mul _ p₂.ne_zero m₃,height_mul _ p₃.ne_zero n₁,
  height_mul _ q₁.ne_zero n₂,height_mul _ q₂.ne_zero hg] at ha
 have t₁:=totalI (n:=0) g p₁ hp₁ Dp
 have t₂:=totalI (n:=0) g p₂ hp₂ Dp
 have t₃:=totalI (n:=0) g p₃ hp₃ Dp
 have u₁:=totalI (n:=2) g q₁ hq₁ Dp
 have u₂:=totalI (n:=2) g q₂ hq₂ Dp
 have z:=total0 g hg hz
 have a₂:=height_floor d p₂.ne_zero
 have a₃:=height_floor d p₃.ne_zero
 have b₁:=height_floor d q₁.ne_zero
 have b₂:=height_floor d q₂.ne_zero
 rw[hp₂] at a₂
 rw[hp₃] at a₃
 rw[hq₁] at b₁
 rw[hq₂] at b₂
 unfold Goal
 omega
end M9
end Aster71.Odd
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 36000
noncomputable section
namespace Aster71.Odd
namespace M9
open Polynomial Finset
open scoped Classical
variable{k:Type} [Field k]{d n i j r t:ℕ}{F G P Q W:k[X][X]}
 {ι:Type} [Fintype ι]{pin msg:ι→k}{μ:ι→ℕ}{w:Rate}{α β:k}
variable{L B R S:ℕ}
theorem Data.goal0(a:Data pin msg μ d L F)(g:Samples pin msg d 178295)(hd:d≤132023)
  (h:Tally pin msg d rate0 F 636924400000):Goal μ d L:=by
 have hu:=a.quota g hd cover0 h
 change 707788800000+600000*(d*11)≤636924400000+600000*L+300000*∑i,(9-μ i) at hu
 unfold Goal
 omega
theorem Data.goal3(a:Data pin msg μ d L F)(g:Samples pin msg d 178295)(hd:d≤132023)
  (h:Tally pin msg d rate3 F 559540212500):Goal μ d L:=by
 have hu:=a.quota g hd cover3 h
 change 609484800000+412500*(d*11)≤559540212500+412500*L+300000*∑i,(9-μ i) at hu
 unfold Goal
 omega
theorem Data.goal11(a:Data pin msg μ d L F)(g:Samples pin msg d 178295)(hd:d≤132023)
  (h:Tally pin msg d rate11 F 575997050000):Goal μ d L:=by
 have hu:=a.quota g hd nk1A h
 change 629145600000+450000*(d*11)≤575997050000+450000*L+300000*∑i,(9-μ i) at hu
 unfold Goal
 omega
variable[CharP k 2130706433]
theorem conclude{G0:k[X][X]}(a:Data pin msg μ d L G0)
  (g:Samples pin msg d 178295)(hd:d≤132023):Goal μ d L:=by
 have n0:=a.nz
 have k0:=a.size
 by_cases b1:∃P:k[X][X],Irreducible P∧P.natDegree=1∧P∣G0
 · obtain⟨P1,p1,k1,G1,rfl⟩:=b1
   have n1:=right_ne_zero_of_mul n0
   have l1:=natDegree_mul p1.ne_zero n1
   by_cases b4:∃P:k[X][X],Irreducible P∧P.natDegree=4∧P∣G1
   · obtain⟨P2,p2,k2,G2,rfl⟩:=b4
     have n2:=right_ne_zero_of_mul n1
     have l2:=natDegree_mul p2.ne_zero n2
     apply a.goal11 g hd
     have eqm:(P1*(P2*G2))=((P1*P2)*G2):=by ring
     rw[eqm]
     have tv:Ticket rate11 [] [0,64767000000,129534000000,194301000000,259068000000] 4 315551800000 575997050000=true:=by decide+kernel
     have hr:G2.natDegree≤4:=by omega
     have es:=residue g hd nan2 n2 hr Dp tv (by
      simp)
     have dp0:(P1*P2).natDegree=5:=by rw[natDegree_mul p1.ne_zero p2.ne_zero];omega
     have ep0:=entry_regular g hd nan2 (regular_pair p1 p2 (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega)
     rw[dp0] at ep0
     have ee0:=Entry.mul (mul_ne_zero p1.ne_zero p2.ne_zero) n2 ep0 es le_rfl
     apply settle (F:=((P1*P2)*G2)) tv hr (by rw[←eqm];omega) Dp
     have cost:rate11.one 5=315551800000:=by decide+kernel
     simpa only[←Nat.add_assoc,cost] using ee0
   by_cases b1:∃P:k[X][X],Irreducible P∧P.natDegree=1∧P∣G1
   · obtain⟨P2,p2,k2,G2,rfl⟩:=b1
     have n2:=right_ne_zero_of_mul n1
     have l2:=natDegree_mul p2.ne_zero n2
     by_cases b1:∃P:k[X][X],Irreducible P∧P.natDegree=1∧P∣G2
     · obtain⟨P3,p3,k3,G3,rfl⟩:=b1
       have n3:=right_ne_zero_of_mul n2
       have l3:=natDegree_mul p3.ne_zero n3
       by_cases b1:∃P:k[X][X],Irreducible P∧P.natDegree=1∧P∣G3
       · obtain⟨P4,p4,k4,G4,rfl⟩:=b1
         have n4:=right_ne_zero_of_mul n3
         have l4:=natDegree_mul p4.ne_zero n4
         by_cases b1:∃P:k[X][X],Irreducible P∧P.natDegree=1∧P∣G4
         · obtain⟨P5,p5,k5,G5,rfl⟩:=b1
           have n5:=right_ne_zero_of_mul n4
           have l5:=natDegree_mul p5.ne_zero n5
           by_cases b1:∃P:k[X][X],Irreducible P∧P.natDegree=1∧P∣G5
           · obtain⟨P6,p6,k6,G6,rfl⟩:=b1
             have n6:=right_ne_zero_of_mul n5
             have l6:=natDegree_mul p6.ne_zero n6
             apply a.goal0 g hd
             have tv:Ticket rate0 [4] [0,79230600000,158461200000,237691800000] 3 388602000000 636924400000=true:=by decide+kernel
             have hr:G6.natDegree≤3:=by omega
             have es:=residue g hd rate0Paid n6 hr Dp tv (by
              intro rowY hy hyG hb
              simp only[List.mem_cons,List.not_mem_nil,or_false] at hb
              · exact b4 ⟨rowY,hy,hb,(dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hyG _) _) _) _) _)⟩)
             have ep5:=entry_regular g hd rate0Paid (regular_prime p6 (by omega) (by omega)) (by omega) (by omega)
             rw[k6] at ep5
             have ee5:=Entry.mul p6.ne_zero n6 ep5 es le_rfl
             have ep4:=entry_regular g hd rate0Paid (regular_prime p5 (by omega) (by omega)) (by omega) (by omega)
             rw[k5] at ep4
             have ee4:=Entry.mul p5.ne_zero (mul_ne_zero p6.ne_zero n6) ep4 ee5 le_rfl
             have ep3:=entry_regular g hd rate0Paid (regular_prime p4 (by omega) (by omega)) (by omega) (by omega)
             rw[k4] at ep3
             have ee3:=Entry.mul p4.ne_zero (mul_ne_zero p5.ne_zero (mul_ne_zero p6.ne_zero n6)) ep3 ee4 le_rfl
             have ep2:=entry_regular g hd rate0Paid (regular_prime p3 (by omega) (by omega)) (by omega) (by omega)
             rw[k3] at ep2
             have ee2:=Entry.mul p3.ne_zero (mul_ne_zero p4.ne_zero (mul_ne_zero p5.ne_zero (mul_ne_zero p6.ne_zero n6))) ep2 ee3 le_rfl
             have ep1:=entry_regular g hd rate0Paid (regular_prime p2 (by omega) (by omega)) (by omega) (by omega)
             rw[k2] at ep1
             have ee1:=Entry.mul p2.ne_zero (mul_ne_zero p3.ne_zero (mul_ne_zero p4.ne_zero (mul_ne_zero p5.ne_zero (mul_ne_zero p6.ne_zero n6)))) ep1 ee2 le_rfl
             have ep0:=entry_regular g hd rate0Paid (regular_prime p1 (by omega) (by omega)) (by omega) (by omega)
             rw[k1] at ep0
             have ee0:=Entry.mul p1.ne_zero (mul_ne_zero p2.ne_zero (mul_ne_zero p3.ne_zero (mul_ne_zero p4.ne_zero (mul_ne_zero p5.ne_zero (mul_ne_zero p6.ne_zero n6))))) ep0 ee1 le_rfl
             apply settle (F:=(P1*(P2*(P3*(P4*(P5*(P6*G6))))))) tv hr (by omega) Dp
             have cost:rate0.one 1+rate0.one 1+rate0.one 1+rate0.one 1+rate0.one 1+rate0.one 1=388602000000:=by decide+kernel
             simpa only[←Nat.add_assoc,cost] using ee0
           apply a.goal11 g hd
           have tv:Ticket rate11 [1,4] [0,59422950000,118845900000,192276300000,251699250000] 4 323835000000 575997050000=true:=by decide+kernel
           have hr:G5.natDegree≤4:=by omega
           have es:=residue g hd nan2 n5 hr Dp tv (by
            intro rowY hy hyG hb
            simp only[List.mem_cons,List.not_mem_nil,or_false] at hb
            rcases hb with hb | hb
            · exact b1 ⟨rowY,hy,hb,hyG⟩
            · exact b4 ⟨rowY,hy,hb,(dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hyG _) _) _) _)⟩)
           have ep4:=entry_regular g hd nan2 (regular_prime p5 (by omega) (by omega)) (by omega) (by omega)
           rw[k5] at ep4
           have ee4:=Entry.mul p5.ne_zero n5 ep4 es le_rfl
           have ep3:=entry_regular g hd nan2 (regular_prime p4 (by omega) (by omega)) (by omega) (by omega)
           rw[k4] at ep3
           have ee3:=Entry.mul p4.ne_zero (mul_ne_zero p5.ne_zero n5) ep3 ee4 le_rfl
           have ep2:=entry_regular g hd nan2 (regular_prime p3 (by omega) (by omega)) (by omega) (by omega)
           rw[k3] at ep2
           have ee2:=Entry.mul p3.ne_zero (mul_ne_zero p4.ne_zero (mul_ne_zero p5.ne_zero n5)) ep2 ee3 le_rfl
           have ep1:=entry_regular g hd nan2 (regular_prime p2 (by omega) (by omega)) (by omega) (by omega)
           rw[k2] at ep1
           have ee1:=Entry.mul p2.ne_zero (mul_ne_zero p3.ne_zero (mul_ne_zero p4.ne_zero (mul_ne_zero p5.ne_zero n5))) ep1 ee2 le_rfl
           have ep0:=entry_regular g hd nan2 (regular_prime p1 (by omega) (by omega)) (by omega) (by omega)
           rw[k1] at ep0
           have ee0:=Entry.mul p1.ne_zero (mul_ne_zero p2.ne_zero (mul_ne_zero p3.ne_zero (mul_ne_zero p4.ne_zero (mul_ne_zero p5.ne_zero n5)))) ep0 ee1 le_rfl
           apply settle (F:=(P1*(P2*(P3*(P4*(P5*G5)))))) tv hr (by omega) Dp
           have cost:rate11.one 1+rate11.one 1+rate11.one 1+rate11.one 1+rate11.one 1=323835000000:=by decide+kernel
           simpa only[←Nat.add_assoc,cost] using ee0
         apply a.goal11 g hd
         have tv:Ticket rate11 [1,4] [0,59422950000,118845900000,192276300000,251699250000,315551800000] 5 259068000000 575997050000=true:=by decide+kernel
         have hr:G4.natDegree≤5:=by omega
         have es:=residue g hd nan2 n4 hr Dp tv (by
          intro rowY hy hyG hb
          simp only[List.mem_cons,List.not_mem_nil,or_false] at hb
          rcases hb with hb | hb
          · exact b1 ⟨rowY,hy,hb,hyG⟩
          · exact b4 ⟨rowY,hy,hb,(dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hyG _) _) _)⟩)
         have ep3:=entry_regular g hd nan2 (regular_prime p4 (by omega) (by omega)) (by omega) (by omega)
         rw[k4] at ep3
         have ee3:=Entry.mul p4.ne_zero n4 ep3 es le_rfl
         have ep2:=entry_regular g hd nan2 (regular_prime p3 (by omega) (by omega)) (by omega) (by omega)
         rw[k3] at ep2
         have ee2:=Entry.mul p3.ne_zero (mul_ne_zero p4.ne_zero n4) ep2 ee3 le_rfl
         have ep1:=entry_regular g hd nan2 (regular_prime p2 (by omega) (by omega)) (by omega) (by omega)
         rw[k2] at ep1
         have ee1:=Entry.mul p2.ne_zero (mul_ne_zero p3.ne_zero (mul_ne_zero p4.ne_zero n4)) ep1 ee2 le_rfl
         have ep0:=entry_regular g hd nan2 (regular_prime p1 (by omega) (by omega)) (by omega) (by omega)
         rw[k1] at ep0
         have ee0:=Entry.mul p1.ne_zero (mul_ne_zero p2.ne_zero (mul_ne_zero p3.ne_zero (mul_ne_zero p4.ne_zero n4))) ep0 ee1 le_rfl
         apply settle (F:=(P1*(P2*(P3*(P4*G4))))) tv hr (by omega) Dp
         have cost:rate11.one 1+rate11.one 1+rate11.one 1+rate11.one 1=259068000000:=by decide+kernel
         simpa only[←Nat.add_assoc,cost] using ee0
       by_cases b3:∃P:k[X][X],Irreducible P∧P.natDegree=3∧P∣G3
       · obtain⟨P4,p4,k4,G4,rfl⟩:=b3
         have n4:=right_ne_zero_of_mul n3
         have l4:=natDegree_mul p4.ne_zero n4
         by_cases b3:∃P:k[X][X],Irreducible P∧P.natDegree=3∧P∣G4
         · obtain⟨P5,p5,k5,G5,rfl⟩:=b3
           have n5:=right_ne_zero_of_mul n4
           have l5:=natDegree_mul p5.ne_zero n5
           by_cases h12:P1∣P2
           · by_cases h13:P1∣P3
             · by_cases h45:P4∣P5
               · exact parity g hd p1 p2 p3 p4 p5 k1 k2 k3 k4 k5 h12 h13 h45 n5 (by omega) a
               apply a.goal3 g hd
               have eqm:(P1*(P2*(P3*(P4*(P5*G5)))))=(P1*(P2*(P3*((P4*P5)*G5)))):=by ring
               rw[eqm]
               have tv:Ticket rate3 [] [0] 0 559127175000 559540212500=true:=by decide+kernel
               have hr:G5.natDegree≤0:=by omega
               have es:=residue g hd rate3Paid n5 hr Dp tv (by
                simp)
               have dp3:(P4*P5).natDegree=6:=by rw[natDegree_mul p4.ne_zero p5.ne_zero];omega
               have ep3:=entry_regular g hd rate3Paid (distinct p4 p5 (by omega) (by omega) (by omega) h45) (by omega) (by omega)
               rw[dp3] at ep3
               have ee3:=Entry.mul (mul_ne_zero p4.ne_zero p5.ne_zero) n5 ep3 es le_rfl
               have ep2:=entry_regular g hd rate3Paid (regular_prime p3 (by omega) (by omega)) (by omega) (by omega)
               rw[k3] at ep2
               have ee2:=Entry.mul p3.ne_zero (mul_ne_zero (mul_ne_zero p4.ne_zero p5.ne_zero) n5) ep2 ee3 le_rfl
               have ep1:=entry_regular g hd rate3Paid (regular_prime p2 (by omega) (by omega)) (by omega) (by omega)
               rw[k2] at ep1
               have ee1:=Entry.mul p2.ne_zero (mul_ne_zero p3.ne_zero (mul_ne_zero (mul_ne_zero p4.ne_zero p5.ne_zero) n5)) ep1 ee2 le_rfl
               have ep0:=entry_regular g hd rate3Paid (regular_prime p1 (by omega) (by omega)) (by omega) (by omega)
               rw[k1] at ep0
               have ee0:=Entry.mul p1.ne_zero (mul_ne_zero p2.ne_zero (mul_ne_zero p3.ne_zero (mul_ne_zero (mul_ne_zero p4.ne_zero p5.ne_zero) n5))) ep0 ee1 le_rfl
               apply settle (F:=(P1*(P2*(P3*((P4*P5)*G5))))) tv hr (by rw[←eqm];omega) Dp
               have cost:rate3.one 1+rate3.one 1+rate3.one 1+rate3.one 6=559127175000:=by decide+kernel
               simpa only[←Nat.add_assoc,cost] using ee0
             apply a.goal11 g hd
             have eqm:(P1*(P2*(P3*(P4*(P5*G5)))))=((P1*P3)*(P2*(P4*(P5*G5)))):=by ring
             rw[eqm]
             have tv:Ticket rate11 [] [0] 0 567578100000 575997050000=true:=by decide+kernel
             have hr:G5.natDegree≤0:=by omega
             have es:=residue g hd nan2 n5 hr Dp tv (by
              simp)
             have ep3:=entry_regular g hd nan2 (regular_prime p5 (by omega) (by omega)) (by omega) (by omega)
             rw[k5] at ep3
             have ee3:=Entry.mul p5.ne_zero n5 ep3 es le_rfl
             have ep2:=entry_regular g hd nan2 (regular_prime p4 (by omega) (by omega)) (by omega) (by omega)
             rw[k4] at ep2
             have ee2:=Entry.mul p4.ne_zero (mul_ne_zero p5.ne_zero n5) ep2 ee3 le_rfl
             have ep1:=entry_regular g hd nan2 (regular_prime p2 (by omega) (by omega)) (by omega) (by omega)
             rw[k2] at ep1
             have ee1:=Entry.mul p2.ne_zero (mul_ne_zero p4.ne_zero (mul_ne_zero p5.ne_zero n5)) ep1 ee2 le_rfl
             have dp0:(P1*P3).natDegree=2:=by rw[natDegree_mul p1.ne_zero p3.ne_zero];omega
             have ep0:=entry_regular g hd nan2 (distinct p1 p3 (by omega) (by omega) (by omega) h13) (by omega) (by omega)
             rw[dp0] at ep0
             have ee0:=Entry.mul (mul_ne_zero p1.ne_zero p3.ne_zero) (mul_ne_zero p2.ne_zero (mul_ne_zero p4.ne_zero (mul_ne_zero p5.ne_zero n5))) ep0 ee1 le_rfl
             apply settle (F:=((P1*P3)*(P2*(P4*(P5*G5))))) tv hr (by rw[←eqm];omega) Dp
             have cost:rate11.one 2+rate11.one 1+rate11.one 3+rate11.one 3=567578100000:=by decide+kernel
             simpa only[←Nat.add_assoc,cost] using ee0
           apply a.goal11 g hd
           have eqm:(P1*(P2*(P3*(P4*(P5*G5)))))=((P1*P2)*(P3*(P4*(P5*G5)))):=by ring
           rw[eqm]
           have tv:Ticket rate11 [] [0] 0 567578100000 575997050000=true:=by decide+kernel
           have hr:G5.natDegree≤0:=by omega
           have es:=residue g hd nan2 n5 hr Dp tv (by
            simp)
           have ep3:=entry_regular g hd nan2 (regular_prime p5 (by omega) (by omega)) (by omega) (by omega)
           rw[k5] at ep3
           have ee3:=Entry.mul p5.ne_zero n5 ep3 es le_rfl
           have ep2:=entry_regular g hd nan2 (regular_prime p4 (by omega) (by omega)) (by omega) (by omega)
           rw[k4] at ep2
           have ee2:=Entry.mul p4.ne_zero (mul_ne_zero p5.ne_zero n5) ep2 ee3 le_rfl
           have ep1:=entry_regular g hd nan2 (regular_prime p3 (by omega) (by omega)) (by omega) (by omega)
           rw[k3] at ep1
           have ee1:=Entry.mul p3.ne_zero (mul_ne_zero p4.ne_zero (mul_ne_zero p5.ne_zero n5)) ep1 ee2 le_rfl
           have dp0:(P1*P2).natDegree=2:=by rw[natDegree_mul p1.ne_zero p2.ne_zero];omega
           have ep0:=entry_regular g hd nan2 (distinct p1 p2 (by omega) (by omega) (by omega) h12) (by omega) (by omega)
           rw[dp0] at ep0
           have ee0:=Entry.mul (mul_ne_zero p1.ne_zero p2.ne_zero) (mul_ne_zero p3.ne_zero (mul_ne_zero p4.ne_zero (mul_ne_zero p5.ne_zero n5))) ep0 ee1 le_rfl
           apply settle (F:=((P1*P2)*(P3*(P4*(P5*G5))))) tv hr (by rw[←eqm];omega) Dp
           have cost:rate11.one 2+rate11.one 1+rate11.one 3+rate11.one 3=567578100000:=by decide+kernel
           simpa only[←Nat.add_assoc,cost] using ee0
         apply a.goal11 g hd
         have tv:Ticket rate11 [1,3,4] [0,59422950000,118845900000,178268850000] 3 386577300000 575997050000=true:=by decide+kernel
         have hr:G4.natDegree≤3:=by omega
         have es:=residue g hd nan2 n4 hr Dp tv (by
          intro rowY hy hyG hb
          simp only[List.mem_cons,List.not_mem_nil,or_false] at hb
          rcases hb with hb | hb | hb
          · exact b1 ⟨rowY,hy,hb,(dvd_mul_of_dvd_right hyG _)⟩
          · exact b3 ⟨rowY,hy,hb,hyG⟩
          · exact b4 ⟨rowY,hy,hb,(dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hyG _) _) _)⟩)
         have ep3:=entry_regular g hd nan2 (regular_prime p4 (by omega) (by omega)) (by omega) (by omega)
         rw[k4] at ep3
         have ee3:=Entry.mul p4.ne_zero n4 ep3 es le_rfl
         have ep2:=entry_regular g hd nan2 (regular_prime p3 (by omega) (by omega)) (by omega) (by omega)
         rw[k3] at ep2
         have ee2:=Entry.mul p3.ne_zero (mul_ne_zero p4.ne_zero n4) ep2 ee3 le_rfl
         have ep1:=entry_regular g hd nan2 (regular_prime p2 (by omega) (by omega)) (by omega) (by omega)
         rw[k2] at ep1
         have ee1:=Entry.mul p2.ne_zero (mul_ne_zero p3.ne_zero (mul_ne_zero p4.ne_zero n4)) ep1 ee2 le_rfl
         have ep0:=entry_regular g hd nan2 (regular_prime p1 (by omega) (by omega)) (by omega) (by omega)
         rw[k1] at ep0
         have ee0:=Entry.mul p1.ne_zero (mul_ne_zero p2.ne_zero (mul_ne_zero p3.ne_zero (mul_ne_zero p4.ne_zero n4))) ep0 ee1 le_rfl
         apply settle (F:=(P1*(P2*(P3*(P4*G4))))) tv hr (by omega) Dp
         have cost:rate11.one 1+rate11.one 1+rate11.one 1+rate11.one 3=386577300000:=by decide+kernel
         simpa only[←Nat.add_assoc,cost] using ee0
       apply a.goal3 g hd
       have tv:Ticket rate3 [1,3,4] [0,54471037500,121510825000,175981862500,243021650000,308916733522,364826175000] 6 194301000000 559540212500=true:=by decide+kernel
       have hr:G3.natDegree≤6:=by omega
       have es:=residue g hd rate3Paid n3 hr Dp tv (by
        intro rowY hy hyG hb
        simp only[List.mem_cons,List.not_mem_nil,or_false] at hb
        rcases hb with hb | hb | hb
        · exact b1 ⟨rowY,hy,hb,hyG⟩
        · exact b3 ⟨rowY,hy,hb,hyG⟩
        · exact b4 ⟨rowY,hy,hb,(dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hyG _) _)⟩)
       have ep2:=entry_regular g hd rate3Paid (regular_prime p3 (by omega) (by omega)) (by omega) (by omega)
       rw[k3] at ep2
       have ee2:=Entry.mul p3.ne_zero n3 ep2 es le_rfl
       have ep1:=entry_regular g hd rate3Paid (regular_prime p2 (by omega) (by omega)) (by omega) (by omega)
       rw[k2] at ep1
       have ee1:=Entry.mul p2.ne_zero (mul_ne_zero p3.ne_zero n3) ep1 ee2 le_rfl
       have ep0:=entry_regular g hd rate3Paid (regular_prime p1 (by omega) (by omega)) (by omega) (by omega)
       rw[k1] at ep0
       have ee0:=Entry.mul p1.ne_zero (mul_ne_zero p2.ne_zero (mul_ne_zero p3.ne_zero n3)) ep0 ee1 le_rfl
       apply settle (F:=(P1*(P2*(P3*G3)))) tv hr (by omega) Dp
       have cost:rate3.one 1+rate3.one 1+rate3.one 1=194301000000:=by decide+kernel
       simpa only[←Nat.add_assoc,cost] using ee0
     apply a.goal11 g hd
     have tv:Ticket rate11 [1,4] [0,59422950000,118845900000,192276300000,251699250000,315551800000,384552600000,446059924620] 7 129534000000 575997050000=true:=by decide+kernel
     have hr:G2.natDegree≤7:=by omega
     have es:=residue g hd nan2 n2 hr Dp tv (by
      intro rowY hy hyG hb
      simp only[List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with hb | hb
      · exact b1 ⟨rowY,hy,hb,hyG⟩
      · exact b4 ⟨rowY,hy,hb,(dvd_mul_of_dvd_right hyG _)⟩)
     have ep1:=entry_regular g hd nan2 (regular_prime p2 (by omega) (by omega)) (by omega) (by omega)
     rw[k2] at ep1
     have ee1:=Entry.mul p2.ne_zero n2 ep1 es le_rfl
     have ep0:=entry_regular g hd nan2 (regular_prime p1 (by omega) (by omega)) (by omega) (by omega)
     rw[k1] at ep0
     have ee0:=Entry.mul p1.ne_zero (mul_ne_zero p2.ne_zero n2) ep0 ee1 le_rfl
     apply settle (F:=(P1*(P2*G2))) tv hr (by omega) Dp
     have cost:rate11.one 1+rate11.one 1=129534000000:=by decide+kernel
     simpa only[←Nat.add_assoc,cost] using ee0
   apply a.goal11 g hd
   have tv:Ticket rate11 [1,4] [0,59422950000,118845900000,192276300000,251699250000,315551800000,384552600000,446059924620,507828100000] 8 64767000000 575997050000=true:=by decide+kernel
   have hr:G1.natDegree≤8:=by omega
   have es:=residue g hd nan2 n1 hr Dp tv (by
    intro rowY hy hyG hb
    simp only[List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with hb | hb
    · exact b1 ⟨rowY,hy,hb,hyG⟩
    · exact b4 ⟨rowY,hy,hb,hyG⟩)
   have ep0:=entry_regular g hd nan2 (regular_prime p1 (by omega) (by omega)) (by omega) (by omega)
   rw[k1] at ep0
   have ee0:=Entry.mul p1.ne_zero n1 ep0 es le_rfl
   apply settle (F:=(P1*G1)) tv hr (by omega) Dp
   have cost:rate11.one 1=64767000000:=by decide+kernel
   simpa only[←Nat.add_assoc,cost] using ee0
 apply a.goal3 g hd
 have tv:Ticket rate3 [1] [0,54471037500,121510825000,184832025000,250010125000,308916733522,371520950000,434842150000,500020250000,558926858522] 9 0 559540212500=true:=by decide+kernel
 have hr:G0.natDegree≤9:=by omega
 have es:=residue g hd rate3Paid n0 hr Dp tv (by
  intro rowY hy hyG hb
  simp only[List.mem_cons,List.not_mem_nil,or_false] at hb
  · exact b1 ⟨rowY,hy,hb,hyG⟩)
 apply settle (F:=G0) tv hr (by omega) Dp
 simpa only[zero_add] using es
end M9
end Aster71.Odd
end
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency true
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{a b c d e f h i j l m n p q r s t u v w:ℕ}
 {F G H Q R:Form k}{x y:Shape}{α β:k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable[CharP k 2130706433]
private theorem m9Back(h:Back α (pd 2 (pd 2 (tube α β (H)))) r n)
  (h₀:Back α (pd 2 (tube α β (pd 0 (H)))) (r+3) n):
  Back α (pd 2 (tube α β (pd 3 (H)))) r n:=by
 have hu:IsUnit (cc (6)):=by
  rw[map_ofNat]
  exact six_unit (cc)
 refine Back.trim (u:=6) hu ?_ h₀
 rw[show lineX α^3*(pd 2 (tube α β (pd 0 (H))))+cc (6)*(pd 2 (tube α β (pd 3 (H)))) =
    pd 2 (pd 2 (tube α β (H))) by
  simp only[jet2,map_ofNat,pderiv_mul,map_add,numeral,
    map_neg,lp,neg_zero,zero_mul,zero_add]]
 exact h
private theorem m9Linear(ho:Raw.index H≤6)
  (h:lineX α^m∣tube α β H)(hj:j≤9)(hm:j< m):
  lineX α∣tube α β (iter 0 j (pd 3 (pd 3 H))):=by
 have s:Sharp α β H 6 (j+2):=front (r:=6) (n:=j+2) h (by omega)
 have s0:Sharp α β (pd 0 H) 6 (j+1):=Sharp.down (n:=j+1) s ho (by omega)
 have s00:Sharp α β (pd 0 (pd 0 H)) 6 j:=Sharp.down (n:=j) s0 (index_lo 0 ho) (by omega)
 have s3:Sharp α β (pd 3 H) 3 (j+1):=
  back3_ (r:=3) (n:=j+1) (front (r:=3) (n:=j+1) (partial_local 2 h) (by omega)) s0
 have s03:Sharp α β (pd 0 (pd 3 H)) 3 j:=
  Sharp.down (n:=j) s3 ((index_lo 3 ho).trans (by decide:6-(3:Coord).val≤3)) (by omega)
 have s30:Sharp α β (pd 3 (pd 0 H)) 3 j:=by
  rw[pderiv_comm 3 0 H]
  exact s03
 have s2_0:Back α (pd 2 (tube α β (pd 0 H))) 3 j:=by
  simpa only[jet2,map_ofNat] using Back.join (v:=6) (r:=3) (q:=3) s00 s30
 have s2_3:=m9Back (r:=0) (n:=j)
  (front (r:=0) (n:=j) (partial_local 2 (partial_local 2 h)) (by omega)) s2_0
 have s33:Sharp α β (pd 3 (pd 3 H)) 0 j:=back3_ (r:=0) (n:=j) s2_3 s03
 have h0:Raw.index (pd 3 (pd 3 H))≤0:=index_lo 3 (index_lo 3 ho)
 simpa only[Nat.sub_zero,iter_zero] using
  (at_top (α:=α) (β:=β) h0 (show j≤14 by omega) (Nat.zero_le j)).mp (s33 j le_rfl)
end Triple
end Aster71.Contact
end
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
open Bevel
variable{F G:Form k}{α β:k}
open Contact.Triple.LineEight
private theorem m9Guard(ho:Raw.index H≤6)
  (h:lineX α^m∣tube α β H)(j:ℕ)(hj:j≤9):
  lineX α^(Odd.M9.due m j)∣tube α β (iter 0 j (pd 3 (pd 3 H))):=by
 have h0:Raw.index (pd 3 (pd 3 H))≤0:=index_lo 3 (index_lo 3 ho)
 by_cases ha:Odd.M9.due m j≤ m-1-1-j
 · exact(pow_dvd_pow _ ha).trans (flat_jet_iter h0 (partial_drop (partial_drop h)) j)
 by_cases hb:Odd.M9.due m j≤ min m 7-1-j
 · exact(pow_dvd_pow _ hb).trans (flat_jet_iter h0 (second_drop h) j)
 unfold Odd.M9.due at *
 by_cases hc:max (min m 9-2-j) ((min m 9+1-j)/2)≤1
 · apply(pow_dvd_pow _ hc).trans
   rw[pow_one]
   exact m9Linear ho h hj (by omega)
 rcases show j=5∨j=6 by omega with rfl|rfl
 · exact(pow_dvd_pow _ (show _≤2 by omega)).trans (floor7w ho h (by omega))
 exact(pow_dvd_pow _ (show _≤2 by omega)).trans (twice8 ho h (by omega))
theorem Trace.nineScalar(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (ht:Clipped.endWeight H=2)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hb:H.totalDegree≤11)(hq:Bevel.topPair H=2)(hs:topSlope H≤14)
  (hd:600<D.natDegree)(htop:D.natDegree≤952):
  let L:=altitude (131071+D.natDegree) H
  1586300≤(∑i,(9-μ i))+(L+(500*(L-1538000)+999)/1000)+22*(952-D.natDegree):=by
 intro L
 have hx:ord (axis22 0 0 2)=6:=by rw[axisOrd]<;>decide
 have hl:(axis22 0 0 2).degree=2:=by rw[axisDegree]<;>decide
 have hn:cut (axis22 0 0 2) H≠0:=by
  rw[axisCut]
  exact second_ne ht
 have hmax (y:Shape) (hy:y∈H.support) (_:ord y=6):
   y.degree≤9+(axis22 0 0 2).degree:=by
  rw[hl]
  exact(le_totalDegree hy).trans hb
 obtain⟨P,hp',hn',hr,hm⟩:=singleOfCut hu hx hmax hn (131071+D.natDegree)
 rw[hl] at hm
 have hv (i:I) (j:ℕ) (hj:j≤9):
   lineX (grid ρ i)^(Odd.M9.due (μ i) j) ∣
    tube (grid ρ i) (word ρ fam i) (iter 0 j (cut (axis22 0 0 2) H)):=by
  rw[axisCut]
  exact m9Guard hu.le (hp i).divides j hj
 have ha:Odd.M9.Data (grid ρ) (word ρ fam) μ (131071+D.natDegree) L P:=
  ⟨hn',hr,fun i j hj=>mapCut hp' (by omega) (hv i j hj),hm⟩
 have hb':=Odd.M9.conclude ha τ.oddSamples (by omega)
 unfold Odd.M9.Goal at hb'
 rw[show 132023-(131071+D.natDegree)=952-D.natDegree by omega] at hb'
 exact hb'
end Aster71.Swell
end
end NineScalar
/- End quadratic degree eleven, nine-contact reserve. -/
section QuadSixteen
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.Triple.LineEight.Sixteen
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Aster71.Bevel
open scoped Classical Pointwise
local notation "Coord" => Fin 4
local notation "pd" => MvPolynomial.pderiv
variable{k:Type} [Field k][CharP k 2130706433]{a b c d i j m n r:ℕ}
 {F G H:Form k}{x y:Shape}{α β:k}
/-- Only the order-n derivatives enter a single horizontal row. -/
def Bound(H:Form k)(n r:ℕ):Prop:=
 ∀i j:ℕ,i+j=n→ r<j→iter 0 i (iter 1 j H)=0
theorem Bound.next0(h:Bound H (n+1) r):Bound (pd 0 H) n r:=by
 intro i j hq hr
 rw[iter_pd 1 0,←iter_next 0]
 exact h _ _ (by omega) hr
theorem Bound.next1(h:Bound H (n+1) (r+1)):Bound (pd 1 H) n r:=by
 intro i j hq hr
 rw[←iter_next 1]
 exact h _ _ (by omega) (by omega)
theorem vanishing(he:∀i j:ℕ,i+j=n→iter 0 i (iter 1 j H)=0):
  iter 0 n (tube α β H)=0:=by
 induction n generalizing H with
 | zero=>
  have h:H=0:=he 0 0 rfl
  rw[h,map_zero,iter_zero]
 | succ n ih=>
  have h0:iter 0 n (tube α β (pd 0 H))=0:=by
   apply ih
   intro i j hq
   rw[iter_pd 1 0,←iter_next 0]
   exact he _ _ (by omega)
  have h1:iter 0 n (tube α β (pd 1 H))=0:=by
   apply ih
   intro i j hq
   rw[←iter_next 1]
   exact he _ _ (by omega)
  rw[iter_jet,h0,h1,mul_zero,add_zero]
theorem leading(ho:Bound H n r):
  ∃B:Form k,lineX α^r*iter 0 n (tube α β H) =
   lineX α^n*(term α β H n r+lineX α*B):=by
 induction n generalizing r H with
 | zero=>
  cases r with
  | zero=>exact⟨0,by simp[term]⟩
  | succ r=>exact⟨lineX α^r*tube α β H,by simp[term,pow_succ'];ring⟩
 | succ n ih=>
  rw[iter_jet]
  cases r with
  | zero=>
   have h1:iter 0 n (tube α β (pd 1 H))=0:=by
    apply vanishing
    intro i j hq
    rw[←iter_next 1]
    exact ho _ _ (by omega) (by omega)
   obtain⟨B,hB⟩:=ih ho.next0
   refine⟨B,?_⟩
   simp only[h1,pow_zero,one_mul,add_zero] at hB ⊢
   rw[hB,term_base,pow_succ' (lineX α) n,mul_assoc]
  | succ r=>
   obtain⟨B,hB⟩:=ih ho.next0
   obtain⟨C',hC⟩:=ih ho.next1
   refine⟨B+C',?_⟩
   rw[mul_add,show lineX α^(r+1)*(lineX α*iter 0 n (tube α β (pd 0 H))) =
    lineX α*(lineX α^(r+1)*iter 0 n (tube α β (pd 0 H))) by ring,
    hB,pow_succ' (lineX α) r,mul_assoc,hC,←term_step,pow_succ' (lineX α) n]
   ring
theorem row(ho:Bound H n r)(hr:r≤n):
  ∃B:Form k,iter 0 n (tube α β H) =
   lineX α^(n-r)*(term α β H n r+lineX α*B):=by
 obtain⟨B,hB⟩:=leading (α:=α) (β:=β) ho
 refine⟨B,?_⟩
 apply mul_left_cancel₀ (pow_ne_zero r (lineX_ne α))
 rw[hB,←mul_assoc,←pow_add,Nat.add_sub_of_le hr]
theorem lower(ho:Bound H n r)(hr:r≤n):
  ∃B:Form k,iter 0 n (tube α β H)=lineX α^(n-r)*B:=by
 obtain⟨B,hB⟩:=row (α:=α) (β:=β) ho hr
 exact⟨_,hB⟩
/-- At slope twenty, a term of degree fifteen can be charged immediately.
    When none is present, derivatives of that degree have at most four
    indices different from zero. -/
def NoMiddle(H:Form k):Prop:=
 ∀x∈H.support,Finsupp.weight Bevel.slope x=20→x.degree≠15
theorem vanishes(hs:topSlope H=20)(hm:NoMiddle H)
  (hd:a+b+c+d=15)(hu:4<b+c+d):
  iter 0 a (iter 1 b (iter 2 c (iter 3 d H)))=0:=by
 by_contra hn
 obtain⟨y,hy⟩:=support_nonempty.mpr hn
 have h:=step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
 have hl:Finsupp.weight Bevel.slope _≤20:=
  (Finset.le_sup (f:=Finsupp.weight Bevel.slope) h).trans hs.le
 apply hm _ h
 · rw[slope_eq,deg_eq] at hl ⊢
   simp at hl ⊢
   omega
 · rw[slope_eq,deg_eq] at hl
   rw[deg_eq]
   simp at hl ⊢
   omega
theorem bound(hs:topSlope H=20)(hm:NoMiddle H)
  (hd:n+a+c+d=15)(hr:r+c+d=4):
  Bound (iter 0 a (iter 2 c (iter 3 d H))) n r:=by
 intro i j he hj
 have shift (l:ℕ) (P:Form k):
   iter 0 i (iter 1 j (iter 0 l P))=iter 0 (i+l) (iter 1 j P):=by
  induction l with
  | zero=>rfl
  | succ l ih=>
   rw[iter_more 0 l,iter_pd 1 0,iter_pd 0 0,ih,Nat.add_succ,iter_more 0 (i+l)]
 rw[shift]
 exact vanishes hs hm (by omega) (by omega)
theorem affine(hs:topSlope H=20)(hx:Finsupp.weight Bevel.slope x=19):
  topSlope (cut x H)≤1:=by
 apply Finset.sup_le
 intro y hy
 unfold cut at hy
 have h:=step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
 rw[show y+Finsupp.single 0 (x 0)+Finsupp.single 1 (x 1)+Finsupp.single 2 (x 2)
   + Finsupp.single 3 (x 3)=y+x by ext i;fin_cases i<;>simp] at h
 have hl:Finsupp.weight Bevel.slope (y+x)≤20:=
  (Finset.le_sup (f:=Finsupp.weight Bevel.slope) h).trans hs.le
 rw[map_add,hx] at hl
 omega
theorem shortRow (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H) :
    lineX α^(min m 12 - 10) ∣ tube α β (iter 0 7 (iter 1 6 H)) := by
  by_cases hm : 11≤m
  · obtain ⟨B,hB⟩ := rowbase (n:=13) ho h (by omega)
    by_cases hm' : 12≤m
    · rw [show min m 12 - 10 = 2 by omega]
      obtain ⟨G,hG⟩ := row3 (n:=12) ho h (by omega)
      simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
        show Nat.choose 13 6=1716 by decide,show Nat.choose 13 5=1287 by decide,
        show Nat.choose 12 6=924 by decide,show Nat.choose 12 5=792 by decide,
        Nat.cast_ofNat,one_mul] at hB hG
      apply strip_unit (small_unit (n:=1716) (by decide) (by decide))
      refine ⟨8*B - 13*G,?_⟩
      linear_combination 8 * hB - 13 * hG
    rw [show min m 12 - 10 = 1 by omega,pow_one]
    simp only [pair,term,Nat.reduceSub,
      show Nat.choose 13 6=1716 by decide,show Nat.choose 13 5=1287 by decide,
      Nat.cast_ofNat,one_mul] at hB
    apply strip_unit (small_unit (n:=1716) (by decide) (by decide))
    refine ⟨lineX α*B - 1287*tube α β (iter 0 8 (iter 1 5 H)),?_⟩
    linear_combination hB
  rw [show min m 12 - 10 = 0 by omega,pow_zero]
  exact one_dvd _

theorem longRow(hs:topSlope H=20)(hm:NoMiddle H)(ho:ord x≤6)
  (hd:x.degree=15)(hx:Finsupp.weight Bevel.slope x=19)
  (h:lineX α^m∣tube α β H):
  lineX α^(min m 12-11)∣tube α β (cut x H):=by
 by_cases he:12≤ m
 swap
 · rw[show min m 12-11=0 by omega,pow_zero]
   exact one_dvd _
 rw[show min m 12-11=1 by omega,pow_one]
 have hz:lineX α^12∣tube α β H:=(pow_dvd_pow _ he).trans h
 rw[slope_eq] at hx
 rw[ord_eq] at ho
 rw[deg_eq] at hd hx
 have h0:x 0=11:=by omega
 have cases:(x 1=4∧x 2=0∧x 3=0)∨(x 1=3∧x 2=1∧x 3=0) ∨
   (x 1=3∧x 2=0∧x 3=1)∨(x 1=2∧x 2=2∧x 3=0):=by omega
 have hv:Bound (pd 0 H) 14 4:=
  bound (a:=1) (c:=0) (d:=0) hs hm Dp Dp
 unfold cut
 rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩<;>rw[h0,a,b,c]
 · change lineX α∣tube α β (iter 0 11 (iter 1 4 H))
   have hu:Bound H 15 4:=
    bound (a:=0) (c:=0) (d:=0) hs hm Dp Dp
   obtain⟨B,hB⟩:=row (α:=α) (β:=β) hu Dp
   obtain⟨W,hW⟩:=iter_clean 0 15 hz
   rw[hB] at hW
   simp only[term,Nat.reduceSub,show Nat.choose 15 4=1365 by decide,Nat.cast_ofNat] at hW
   apply strip_unit (small_unit (n:=1365) Dp Dp)
   refine⟨W-B,?_⟩
   apply mul_left_cancel₀ (pow_ne_zero 11 (lineX_ne α))
   simp only[Nat.cast_ofNat]
   linear_combination hW
 · change lineX α∣tube α β (iter 0 11 (iter 1 3 (pd 2 H)))
   have hu:Bound (pd 2 H) 14 3:=
    bound (a:=0) (c:=1) (d:=0) hs hm Dp Dp
   obtain⟨B,hB⟩:=row (α:=α) (β:=β) hu Dp
   obtain⟨C',hC⟩:=lower (α:=α) (β:=β) hv Dp
   obtain⟨W,hW⟩:=iter_clean 0 14 (partial_local 1 hz)
   rw[jet1,iter_plus,iter_power,iter_mtwo,hB,hC] at hW
   simp only[term,Nat.reduceSub,show Nat.choose 14 3=364 by decide,Nat.cast_ofNat] at hW
   apply strip_unit (small_unit (n:=728) Dp Dp)
   refine⟨C'-2*B-W,?_⟩
   apply mul_left_cancel₀ (pow_ne_zero 11 (lineX_ne α))
   simp only[Nat.cast_ofNat]
   linear_combination -hW
 · change lineX α∣tube α β (iter 0 11 (iter 1 3 (pd 3 H)))
   have hu:Bound (pd 3 H) 14 3:=
    bound (a:=0) (c:=0) (d:=1) hs hm Dp Dp
   obtain⟨B,hB⟩:=row (α:=α) (β:=β) hu Dp
   obtain⟨C',hC⟩:=lower (α:=α) (β:=β) hv Dp
   obtain⟨W,hW⟩:=iter_clean 0 14 (partial_local 2 hz)
   rw[jet2,iter_plus,iter_power,iter_scalar,hB,hC] at hW
   simp only[term,Nat.reduceSub,show Nat.choose 14 3=364 by decide,Nat.cast_ofNat] at hW
   apply strip_unit (small_unit (n:=2184) Dp Dp)
   refine⟨W-lineX α*C'-6*B,?_⟩
   apply mul_left_cancel₀ (pow_ne_zero 11 (lineX_ne α))
   simp only[Nat.cast_ofNat]
   linear_combination hW
 · change lineX α∣tube α β (iter 0 11 (iter 1 2 (pd 2 (pd 2 H))))
   have hu:Bound (pd 2 (pd 2 H)) 13 2:=
    bound (a:=0) (c:=2) (d:=0) hs hm Dp Dp
   have hv':Bound (pd 0 (pd 0 H)) 13 4:=
    bound (a:=2) (c:=0) (d:=0) hs hm Dp Dp
   have hw:Bound (pd 0 (pd 2 H)) 13 3:=
    bound (a:=1) (c:=1) (d:=0) hs hm Dp Dp
   obtain⟨B,hB⟩:=row (α:=α) (β:=β) hu Dp
   obtain⟨C',hC⟩:=lower (α:=α) (β:=β) hv' Dp
   obtain⟨D,hD⟩:=lower (α:=α) (β:=β) hw Dp
   obtain⟨W,hW⟩:=iter_clean 0 13 (partial_local 1 (partial_local 1 hz))
   simp only[jet1,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,zero_mul,zero_add,
    iter_mtwo,iter_power,iter_plus,naP7,hB,hC,hD,
    term,Nat.reduceSub,show Nat.choose 13 2=78 by decide,Nat.cast_ofNat] at hW
   apply strip_unit (small_unit (n:=312) Dp Dp)
   refine⟨W-lineX α*C'+4*D-4*B,?_⟩
   apply mul_left_cancel₀ (pow_ne_zero 11 (lineX_ne α))
   simp only[Nat.cast_ofNat]
   linear_combination hW
end Aster71.Contact.Triple.LineEight.Sixteen
end
end QuadSixteen
noncomputable section
namespace Aster71.Swell
open Finset
open scoped Classical
variable{a b c d e h i j l m n p q r s t u v w:ℕ}
open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable{k:Type} [Field k]{fam:Family}{ρ:K →+* k}{z:K}
 {R H:Form k}{D:Polynomial k}{S:Axis k}{δ γ:ℕ}
 {μ:I→ℕ}{J:Finset I}{P:Polynomial k}
variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 [Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
 [CharP k 2130706433][CharP E 2130706433][Infinite E]
 {φ:MvPolynomial Coord E →ₐ[E] Φ}
 {y:Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam
open Aster71.Contact.Triple
local notation "pd" => MvPolynomial.pderiv
open Bevel
variable{F G:Form k}
open Contact.Triple.LineEight
theorem Trace.quadSixteen(τ:Trace ρ fam D S)(g:Inlet ρ fam R E)
  (hh:PrimeCase fam jets R H)(hu:Raw.index H=6)
  (hb:H.totalDegree=16)(hs:topSlope H=20)
  (hp:∀i,Precision (grid ρ i) (word ρ fam i) H (μ i))
  (hD:D.natDegree≤952):
  2156738≤(∑i,(12-μ i))+altitude (131071+D.natDegree) H +
   15*(952-D.natDegree):=by
 by_cases hm:Sixteen.NoMiddle H
 case neg=>
  unfold Sixteen.NoMiddle at hm
  push Not at hm
  obtain⟨v,hv,ht,hd⟩:=hm
  have h0:v 0<12:=by
   rw[slope_eq,deg_eq] at ht
   rw[deg_eq] at hd
   omega
  have hl:=crest_bound (grid_inj ρ) IRSProfile.card_index hp hv (ht.trans hs.symm) h0
   (131071+D.natDegree)
  rw[hd] at hl
  refine le_trans ?_ (Nat.add_le_add_right hl _)
  omega
 have hn:H≠0:=by intro hz;rw[hz] at hu;simp[Raw.index,weightedTotalDegree] at hu
 obtain⟨v,hv,ht⟩:=H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
  (fun y=>Finsupp.weight Bevel.slope y)
 have ht':Finsupp.weight Bevel.slope v=20:=ht.symm.trans hs
 have ha:v.degree≠15:=hm v hv ht'
 have hd:v.degree≤16:=(le_totalDegree hv).trans hb.le
 have hi:ord v≤6:=(Finset.le_sup (f:=fun y:Shape=>ord y) hv).trans hu.le
 have h0:0<v 0∧14≤v.degree:=by
  rw[slope_eq,deg_eq] at ht'
  rw[ord_eq] at hi
  rw[deg_eq]
  omega
 let x:=v-Finsupp.single (0:Fin 4) 1
 have hx:x 0+1=v 0∧x 1=v 1∧x 2=v 2∧x 3=v 3:=by
  simp[x,Finsupp.single_apply];omega
 have hd':x.degree+1=v.degree:=by rw[deg_eq,deg_eq];omega
 have hi':ord x≤6:=by rw[ord_eq] at hi ⊢;omega
 have ht'':Finsupp.weight Bevel.slope x=19:=by rw[slope_eq] at ht' ⊢;omega
 have hdiff:pd 0 (cut x H)=cut v H:=by
  unfold cut
  rw[←iter_more,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
 have hn':cut x H≠0:=fun hz=>cut_ne hv hd (by rw[←hdiff,hz,map_zero])
 have hs':=Sixteen.affine hs ht''
 by_cases he:x.degree=15
 · have drop (i:I):=Sixteen.longRow hs hm hi' he ht'' (hp i).divides
   have hr:=τ.collectWide (μ:=μ) g hh hu (affineCost hn' hs') hn' 12 11 1
    Dp drop (fun i j _=>beyond hs' (drop i) j)
   rw[he] at hr
   refine le_trans ?_ (Nat.add_le_add_right hr _)
   omega
 have he':x.degree=13:=by omega
 have shape:x 0=7∧x 1=6∧x 2=0∧x 3=0:=by
  rw[slope_eq,deg_eq] at ht''
  rw[deg_eq] at he'
  rw[ord_eq] at hi'
  omega
 have drop (i:I):lineX (grid ρ i)^(min (μ i) 12-10) ∣
   tube (grid ρ i) (word ρ fam i) (cut x H):=by
  unfold cut
  rw[shape.1,shape.2.1,shape.2.2.1,shape.2.2.2,iter_zero,iter_zero]
  exact Sixteen.shortRow hu.le (hp i).divides
 have hr:=τ.collectWide (μ:=μ) g hh hu (affineCost hn' hs') hn' 12 10 1
  Dp drop (fun i j _=>beyond hs' (drop i) j)
 rw[he'] at hr
 refine le_trans ?_ (Nat.add_le_add_right hr _)
 omega
end Aster71.Swell
end
end
