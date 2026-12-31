import ProximityPrize.SubmissionLower.BendRows
import ProximityPrize.SubmissionLower.BevelGridTwo
set_option Elab.async false
set_option autoImplicit false
set_option linter.all false
section
section MixedTotal
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Aster71.LinearRows
variable{a b u w t:ℕ}

/-- Evaluate the integral by two natural products and one final subtraction. -/
def plain(a w t:ℕ):=
 let z:=w+t/2-2*t
 let n:=min (t/2+1) (w+t/2+1-2*t)
 let h:=2*(a-(t-t/2))+2
 n*(6*(z+1)*(h-z)+(n-1)*(2*n-1)-3*(h+1)*(n-1))/12

theorem plain_eq(ha:w≤a)(t:ℕ):plain a w t=vol a w t:=by
 let z:=rem w t
 let n:=length w t
 let h:=2*(a-cut t)+2
 have hz:z≤h:=by unfold h z rem cut;omega
 let L:=6*(z+1)*(h-z)+(n-1)*(2*n-1)
 let R:=3*(h+1)*(n-1)
 have hh:(2:ℤ)*(a-cut t:ℕ)+2-(z:ℤ)= ↑(h-z):=by unfold h at *;omega
 have he:integrated z (↑(h-z:ℕ)) n=(↑(n*L):ℤ)-↑(n*R):=by
  unfold integrated L R
  by_cases hn:n=0
  · simp[hn]
  simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
   Nat.cast_sub hz,Nat.cast_sub (show 1≤n by omega),
   Nat.cast_sub (show 1≤2*n by omega)]
  ring
 change n*(L-R)/12=(integrated z (2*(a-cut t:ℕ)+2-(z:ℤ)) n/12).toNat
 rw[hh,he,Nat.mul_sub]
 omega

def simple(a w b u q t:ℕ):=
 plain a w t-(if q≤t then plain (a-b) (w-u) (t-q) else 0)

end Aster71.LinearRows

namespace Aster71.Swell
variable{a b c d e i j l q r u w x z:ℕ}{xs:List Node}
open Finset
theorem cropRow(i x:ℕ)(xs:List Node)(a w b u:ℕ):
  rowSeries (LinearRows.simple a w b u 3) w 5 9 0 i x xs =
  rowSeries (LinearRows.simple a w b u 3) (2*w/3) 5 9 0 i x xs:=by
 rw[rowSeries_eq _ (by decide) (Nat.zero_le _),rowSeries_eq _ (by decide) (Nat.zero_le _)]
 symm
 refine sum_subset (fun t ht=> ?_) ?_
 · simp only[mem_Ico] at ht ⊢
   omega
 intro t ht hn
 simp only[mem_Ico] at ht hn
 have h₀:w+t/2+1-2*t=0:=by omega
 have hz:LinearRows.plain a w t=0:=by
  simp only[LinearRows.plain,h₀,Nat.min_zero,Nat.zero_mul,Nat.zero_div]
 rw[LinearRows.simple,hz,Nat.zero_sub,zero_mul]

end Aster71.Swell
end
end MixedTotal

section BevelBank
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}{cuts:List ℕ}{xs:List Node}

def planD(b a w z p r:ℕ)(cuts:List ℕ):RowPlan where
 eval:=fun t=>clearRow a w z p r 0 t-clearRow (a-b) (w-6) (z-2) (p-r) r (2*r) t
 stride:=if r=2 then 2 else 6
 valid:=fun i j=>if r=2 then
  twoInterval w z p 0 i j && twoInterval (w-6) (z-2) (p-r) (2*r) i j
  else threeInterval w z p 0 i j && threeInterval (w-6) (z-2) (p-r) (2*r) i j
 breaks:=cuts

def OrderedD(b a w z p r:ℕ):= ∀t:ℕ,
  (rowC (a-b) (w-6) (z-2) (p-r) r (2*r) t).card≤(rowC a w z p r 0 t).card



end Aster71.Swell
end
end BevelBank

section BevelCards
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset Banner
open scoped Classical
variable{a b c d e h i j k l m n p q r s t u v w x y z:ℕ}{cuts:List ℕ}{xs:List Node}

structure Basics(b u a w l e:ℕ):Prop where
 floor:floorCash u≤cash b u
 small:b*a<2130706433
 labels:a≤l
 bound:l<18000000
 positive:0<e
 large:w≤a
 residual:w-u≤a-b

theorem page_basic(h:pageMix b u a w l e i x xs=true):
  Basics b u a w l e∧chainMix b u a w l e i x xs=true:=by
 rw[pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
 obtain⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩:=h
 exact⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩

structure Card(b u a w l e c:ℕ):Prop extends Basics b u a w l e where
 supply:∀q,start u≤q→ q≤u→ ∃r:ℕ→ℕ,
  (∑t∈range (w+1),increment a w b u q t*r t)≤c ∧
   ∀t≤w,Mixed b u a w l e q t (r t)

theorem card(h:pageMix b u a w l e i x xs=true)
  (hs:∀q,start u≤q→ q≤u→ rowSeries (count a w b u q) w u q 0 i x xs≤c):
  Card b u a w l e c:=by
 obtain⟨ha,hc⟩:=page_basic h
 refine⟨ha,fun q hq hk=>⟨bdr u q i x xs,?_,fun t ht=>bdr_mix ha.positive hk ht hc⟩⟩
 have hp:0<q:=by unfold start at hq;split at hq<;>omega
 have hv:=hs q hq hk
 rw[rowSeries_eq _ hp (Nat.zero_le _),←range_eq_Ico] at hv
 rw[total_eq ha.large ha.residual,total,Contact.loop_eq]
 exact hv

structure CardC(b u a w z l e c:ℕ):Prop extends Basics b u a w l e where
 supply:∃r:ℕ→ℕ,
  (∑t∈range (w+1),Clipped.incrementC a w z b u u t*r t)≤c ∧
   ∀t≤w,Mixed b u a w l e u t (r t)


structure CardD(b u a w z p r l e c:ℕ):Prop extends Basics b u a w l e where
 rule:r=2∨r=3
 supply:OrderedD b a w z p r→ ∃f:ℕ→ℕ,
  (∑t∈range (w+1),DoubleCut.incrementC a w z p r b u (2*r) t*f t)≤c ∧
   ∀t≤w,Mixed b u a w l e u t (f t)

def withinCardCost(c:ℕ)(o:Option ℕ):Bool:=
 match o with
 | none=>false
 | some z=>decide (z≤c)


-- [ag1 esp_rowplan_nat: cardDCheckFast]
private theorem rp_add(a b:ℕ):Nat.add a b=a+b:=rfl
private theorem rp_mul(a b:ℕ):Nat.mul a b=a*b:=rfl
private theorem rp_sub(a b:ℕ):Nat.sub a b=a-b:=rfl
private theorem rp_div(a b:ℕ):Nat.div a b=a/b:=rfl

def newtonNat6(n a b c d e:ℕ):ℕ:=
 let n1:=Nat.sub n 1
 let n2:=Nat.sub n 2
 let n3:=Nat.sub n 3
 let n4:=Nat.sub n 4
 let f1:=Nat.mul n n1
 let f2:=Nat.mul f1 n2
 let f3:=Nat.mul f2 n3
 let f4:=Nat.mul f3 n4
 let nn:=Nat.mul n n
 let n3p:=Nat.mul nn n
 let c0:=Nat.mul n (Nat.sub (Nat.add (Nat.add (Nat.mul nn nn) (Nat.mul 85 nn)) 274)
                (Nat.add (Nat.mul 15 n3p) (Nat.mul 225 n)))
 let c1:=Nat.mul f1 (Nat.sub (Nat.add (Nat.mul 4 n3p) (Nat.mul 219 n))
                (Nat.add (Nat.mul 51 nn) 326))
 let c2:=Nat.mul f2 (Nat.sub (Nat.add (Nat.mul 6 nn) 137) (Nat.mul 57 n))
 let c3:=Nat.mul f3 (Nat.sub (Nat.mul 4 n) 21)
 Nat.sub (Nat.add (Nat.add (Nat.mul c0 a) (Nat.mul c2 c)) (Nat.mul f4 e))
     (Nat.add (Nat.mul c1 b) (Nat.mul c3 d))

theorem newtonNat6_eq{n:ℕ}(hn:6≤n)(a b c d e:ℕ)
  (hnn:0≤newtonSum (n:ℤ) a b c d e):
  (newtonNat6 n a b c d e:ℤ)=newtonSum (n:ℤ) a b c d e:=by
 obtain⟨k,rfl⟩:=Nat.exists_eq_add_of_le hn
 unfold newtonNat6
 dsimp only
 simp only[rp_add,rp_mul,rp_sub]
 have h1:1≤6+k:=by omega
 have h2:2≤6+k:=by omega
 have h3:3≤6+k:=by omega
 have h4:4≤6+k:=by omega
 have hc0:15*((6+k)*(6+k)*(6+k))+225*(6+k) ≤
   (6+k)*(6+k)*((6+k)*(6+k))+85*((6+k)*(6+k))+274:=by
  have he:(6+k)*(6+k)*((6+k)*(6+k))+85*((6+k)*(6+k))+274 =
    15*((6+k)*(6+k)*(6+k))+225*(6+k) +
    (k*k*k*k+9*k*k*k+31*k*k+39*k+40):=by ring
  omega
 have hc1:51*((6+k)*(6+k))+326 ≤
   4*((6+k)*(6+k)*(6+k))+219*(6+k):=by
  have he:4*((6+k)*(6+k)*(6+k))+219*(6+k) =
    51*((6+k)*(6+k))+326+(4*k*k*k+21*k*k+39*k+16):=by ring
  omega
 have hc2:57*(6+k)≤6*((6+k)*(6+k))+137:=by
  have he:6*((6+k)*(6+k))+137=57*(6+k)+(6*k*k+15*k+11):=by ring
  omega
 have hc3:21≤4*(6+k):=by omega
 have hring:
   ((((6+k)*((6+k)*(6+k)*((6+k)*(6+k))+85*((6+k)*(6+k))+274 -
    (15*((6+k)*(6+k)*(6+k))+225*(6+k)))*a +
    (6+k)*(6+k-1)*(6+k-2)*(6*((6+k)*(6+k))+137-57*(6+k))*c +
    (6+k)*(6+k-1)*(6+k-2)*(6+k-3)*(6+k-4)*e:ℕ):ℤ) -
    (((6+k)*(6+k-1)*(4*((6+k)*(6+k)*(6+k))+219*(6+k) -
     (51*((6+k)*(6+k))+326))*b +
     (6+k)*(6+k-1)*(6+k-2)*(6+k-3)*(4*(6+k)-21)*d:ℕ):ℤ)) =
   newtonSum ((6+k:ℕ):ℤ) a b c d e:=by
  simp only[Nat.cast_add,Nat.cast_mul,Nat.cast_sub hc0,Nat.cast_sub hc1,Nat.cast_sub hc2,
   Nat.cast_sub hc3,Nat.cast_sub h1,Nat.cast_sub h2,Nat.cast_sub h3,Nat.cast_sub h4]
  unfold newtonSum
  push_cast
  ring
 have hle:
   (6+k)*(6+k-1)*(4*((6+k)*(6+k)*(6+k))+219*(6+k) -
    (51*((6+k)*(6+k))+326))*b +
   (6+k)*(6+k-1)*(6+k-2)*(6+k-3)*(4*(6+k)-21)*d ≤
   (6+k)*((6+k)*(6+k)*((6+k)*(6+k))+85*((6+k)*(6+k))+274 -
    (15*((6+k)*(6+k)*(6+k))+225*(6+k)))*a +
   (6+k)*(6+k-1)*(6+k-2)*(6*((6+k)*(6+k))+137-57*(6+k))*c +
   (6+k)*(6+k-1)*(6+k-2)*(6+k-3)*(6+k-4)*e:=by
  omega
 rw[Nat.cast_sub hle,hring]

def quadNat6(f:ℕ→ℕ)(n:ℕ):ℕ:=
 match Nat.ble 6 n with
 | true=>newtonNat6 n (f 0) (f 1) (f 2) (f 3) (f 4)
 | false=>
  match n with
  | 0=>0
  | 1=>Nat.mul 120 (f 0)
  | 2=>Nat.mul 120 (Nat.add (f 0) (f 1))
  | 3=>Nat.mul 120 (Nat.add (Nat.add (f 0) (f 1)) (f 2))
  | 4=>Nat.mul 120 (Nat.add (Nat.add (Nat.add (f 0) (f 1)) (f 2)) (f 3))
  | _=>Nat.mul 120 (Nat.add (Nat.add (Nat.add (Nat.add (f 0) (f 1)) (f 2)) (f 3)) (f 4))

theorem quadNat6_eq{f:ℕ→ℕ}{n:ℕ}
  (hnn:0≤quadrature (fun k=>(f k:ℤ)) n):
  (quadNat6 f n:ℤ)=quadrature (fun k=>(f k:ℤ)) n:=by
 unfold quadNat6
 by_cases h6:6≤n
 · rw[Nat.ble_eq.mpr h6]
   obtain⟨m,rfl⟩:=Nat.exists_eq_add_of_le h6
   have hq:quadrature (fun k=>(f k:ℤ)) (6+m) =
     newtonSum ((6+m:ℕ):ℤ) (f 0) (f 1) (f 2) (f 3) (f 4):=by
    have he:6+m=(m+1)+5:=by omega
    rw[he,quadrature]
   rw[hq] at hnn ⊢
   exact newtonNat6_eq (by omega) _ _ _ _ _ hnn
 · have hb:Nat.ble 6 n=false:=by
    cases hq:Nat.ble 6 n
    · rfl
    · exact absurd (Nat.ble_eq.mp hq) h6
   rw[hb]
   have hlt:n<6:=Nat.lt_of_not_ge h6
   interval_cases n <;>
    simp only[quadrature,newtonSum,rp_mul,rp_add,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] <;>
    push_cast<;>ring

theorem quadrature_congr{f g:ℕ→ℤ}{n:ℕ}(h:∀k<n,f k=g k):
  quadrature f n=quadrature g n:=by
 match n with
 | 0=>simp[quadrature,newtonSum]
 | 1=>simp only[quadrature,newtonSum,h 0 (by omega)]<;>push_cast<;>ring
 | 2=>simp only[quadrature,newtonSum,h 0 (by omega),h 1 (by omega)]<;>push_cast<;>ring
 | 3=>simp only[quadrature,newtonSum,h 0 (by omega),h 1 (by omega),h 2 (by omega)]<;>push_cast<;>ring
 | 4=>simp only[quadrature,newtonSum,h 0 (by omega),h 1 (by omega),h 2 (by omega),h 3 (by omega)]<;>push_cast<;>ring
 | m+5=>
  simp only[quadrature,h 0 (by omega),h 1 (by omega),h 2 (by omega),
   h 3 (by omega),h 4 (by omega)]

theorem quadrature_scale3(f:ℕ→ℤ)(n:ℕ):
  quadrature (fun k=>3*f k) n=3*quadrature f n:=by
 unfold quadrature newtonSum
 ring


theorem quad6_step_eq{f:ℕ→ℤ}{fN:ℕ→ℕ}{i j A0 Aneg B r:ℕ}
  (hr:r<6)(hser:Series f 6 i j)
  (hf:∀t∈Ico i j,f t=3*(fN t:ℤ))
  (hlin:∀t∈Ico i j,(Aneg:ℤ)≤(A0:ℤ)+(B:ℤ)*(t:ℤ)):
  quadrature (fun k=>let t:=i+r+6*k;f t*(((A0:ℤ)-Aneg)+B*t)) (many (j-i) 6 r) =
  3*(quadNat6 (fun k=>
   let t:=Nat.add (Nat.add i r) (Nat.mul 6 k)
   Nat.mul (fN t) (Nat.sub (Nat.add A0 (Nat.mul B t)) Aneg)) (many (j-i) 6 r):ℤ):=by
 let g:ℕ→ℕ:=fun k=>
  let t:=Nat.add (Nat.add i r) (Nat.mul 6 k)
  Nat.mul (fN t) (Nat.sub (Nat.add A0 (Nat.mul B t)) Aneg)
 have hpt:∀k< many (j-i) 6 r,
   f (i+r+6*k)*(((A0:ℤ)-Aneg)+B*(i+r+6*k:ℕ))=3*(g k:ℤ):=by
  intro k hk
  have hlt:i+r+6*k<j:=by
   have:=(within (by decide:0<6) hr).mp hk
   omega
  have hmem:i+r+6*k∈Ico i j:=mem_Ico.mpr ⟨by omega,hlt⟩
  have hft:=hf _ hmem
  have hl:=hlin _ hmem
  have hle:Aneg≤A0+B*(i+r+6*k):=by omega
  dsimp only[g]
  simp only[rp_add,rp_mul,rp_sub,Nat.cast_mul,Nat.cast_sub hle,Nat.cast_add]
  rw[hft]
  ring
 have hq1:quadrature (fun k=>let t:=i+r+6*k;f t*(((A0:ℤ)-Aneg)+B*t)) (many (j-i) 6 r) =
   3*quadrature (fun k=>(g k:ℤ)) (many (j-i) 6 r):=by
  rw[←quadrature_scale3]
  exact quadrature_congr hpt
 have hnn3:0≤quadrature (fun k=>let t:=i+r+6*k;f t*(((A0:ℤ)-Aneg)+B*t)) (many (j-i) 6 r):=by
  have hhe:(fun k=>let t:=i+r+6*k;f t*(((A0:ℤ)-Aneg)+B*t)) =
    (fun k=>f (i+r+6*k)*((((A0:ℤ)-Aneg)+B*(i+r:ℕ))+(B*6)*(k:ℤ))):=by
   funext k;dsimp only;push_cast;ring
  rw[hhe, ←quadrature_eq (hser r hr)]
  refine mul_nonneg (by decide) (sum_nonneg fun k hk=> ?_)
  have hlt:=mem_range.mp hk
  have heq:f (i+r+6*k)*((((A0:ℤ)-Aneg)+B*(i+r:ℕ))+(B*6)*(k:ℤ)) =
    f (i+r+6*k)*(((A0:ℤ)-Aneg)+B*(i+r+6*k:ℕ)):=by push_cast;ring
  rw[heq,hpt k hlt]
  positivity
 have hnn:0≤quadrature (fun k=>(g k:ℤ)) (many (j-i) 6 r):=by omega
 rw[hq1,quadNat6_eq hnn]

theorem gridSumNat6_div_eq{f:ℕ→ℤ}{fN:ℕ→ℕ}{i j A0 Aneg B d:ℕ}
  (hser:Series f 6 i j)
  (hf:∀t∈Ico i j,f t=3*(fN t:ℤ))
  (hlin:∀t∈Ico i j,(Aneg:ℤ)≤(A0:ℤ)+(B:ℤ)*(t:ℤ)):
  (gridSum f 6 i j ((A0:ℤ)-Aneg) B).toNat/(720*d) =
  Nat.div
   (let len:=Nat.sub j i
    let g (r:ℕ):ℕ:=
     let n:=Nat.div (Nat.sub (Nat.add len 5) r) 6
     let ir:=Nat.add i r
     quadNat6 (fun k=>
      let t:=Nat.add ir (Nat.mul 6 k)
      Nat.mul (fN t) (Nat.sub (Nat.add A0 (Nat.mul B t)) Aneg)) n
    Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (g 0) (g 1)) (g 2)) (g 3)) (g 4)) (g 5))
   (Nat.mul 240 d):=by
 rw[gridSum,quadratureFast_eq]
 dsimp only[iSum]
 rw[quad6_step_eq (by decide:0<6) hser hf hlin,
   quad6_step_eq (by decide:1<6) hser hf hlin,
   quad6_step_eq (by decide:2<6) hser hf hlin,
   quad6_step_eq (by decide:3<6) hser hf hlin,
   quad6_step_eq (by decide:4<6) hser hf hlin,
   quad6_step_eq (by decide:5<6) hser hf hlin]
 dsimp only[many,rp_add,rp_mul,rp_sub,rp_div]
 have hmany:∀r,(j-i+6-1-r)/6=(j-i+5-r)/6:=fun r=>by
  have:j-i+6-1=j-i+5:=by omega
  rw[this]
 simp only[hmany,zero_add]
 set s0:=quadNat6 (fun k=>fN (i+0+6*k)*(A0+B*(i+0+6*k)-Aneg)) ((j-i+5-0)/6)
 set s1:=quadNat6 (fun k=>fN (i+1+6*k)*(A0+B*(i+1+6*k)-Aneg)) ((j-i+5-1)/6)
 set s2:=quadNat6 (fun k=>fN (i+2+6*k)*(A0+B*(i+2+6*k)-Aneg)) ((j-i+5-2)/6)
 set s3:=quadNat6 (fun k=>fN (i+3+6*k)*(A0+B*(i+3+6*k)-Aneg)) ((j-i+5-3)/6)
 set s4:=quadNat6 (fun k=>fN (i+4+6*k)*(A0+B*(i+4+6*k)-Aneg)) ((j-i+5-4)/6)
 set s5:=quadNat6 (fun k=>fN (i+5+6*k)*(A0+B*(i+5+6*k)-Aneg)) ((j-i+5-5)/6)
 have hsum:3*(s0:ℤ)+3*(s1:ℤ)+3*(s2:ℤ)+3*(s3:ℤ)+3*(s4:ℤ)+3*(s5:ℤ) =
   ((3*(s0+s1+s2+s3+s4+s5):ℕ):ℤ):=by push_cast;ring
 rw[hsum,Int.toNat_natCast,show 720*d=3*(240*d) by omega,
   Nat.mul_div_mul_left _ _ (by decide:0<3)]

-- r = 3 pure-Nat cardD checker (factor of 3 cancelled: 720 -> 240)
private def clearVol3C(w1 aw21 z p2 q t:ℕ):ℕ:=
 match Nat.ble q t with
 | false=>0
 | true=>
  let u:=Nat.sub t q
  let st1:=Nat.mod u 2
  let st2:=Nat.sub u p2
  let st:=match Nat.ble st1 st2 with | true=>st2 | false=>st1
  let u3:=Nat.div u 3
  let mz:=match Nat.ble z u3 with | true=>z | false=>u3
  let len:=Nat.div (Nat.sub (Nat.add mz 2) st) 2
  Nat.mul (Nat.mul (Nat.sub w1 u) len) (Nat.add (Nat.add aw21 st) len)


private def evalPt3(w1 aw21 z p2 w1' aw21' z' p2' A0 Aneg B t:ℕ):ℕ:=
 Nat.mul (Nat.sub (clearVol3C w1 aw21 z p2 0 t) (clearVol3C w1' aw21' z' p2' 6 t))
     (Nat.sub (Nat.add A0 (Nat.mul B t)) Aneg)

private def gridSum6D3(w1 aw21 z p2 w1' aw21' z' p2' i j A0 Aneg B:ℕ):ℕ:=
 let len:=Nat.sub j i
 let g (r:ℕ):ℕ:=
  let n:=Nat.div (Nat.sub (Nat.add len 5) r) 6
  let ir:=Nat.add i r
  quadNat6 (fun k=>
   evalPt3 w1 aw21 z p2 w1' aw21' z' p2' A0 Aneg B (Nat.add ir (Nat.mul 6 k))) n
 Nat.add (Nat.add (Nat.add (Nat.add (Nat.add (g 0) (g 1)) (g 2)) (g 3)) (g 4)) (g 5)

private def threeIntFast(w1 z3_1 z3 p2_1 p2 q i j:ℕ):Bool:=
 Nat.ble j q || Nat.ble w1 i ||
 (Nat.ble q i && Nat.ble j w1 &&
  (Nat.ble j z3_1 ||
   (Nat.ble z3 i && Nat.ble j p2_1) ||
   Nat.ble p2 i))


private def splitD3Fast(w1 aw21 z z3 z3_1 p2 p2_1 w1' w1'6 aw21' z' z3' z3'1 p2' p2'6 p2'61 j A0 Aneg B d:ℕ):
  ℕ→ List ℕ→Option ℕ
 | i,[]=>
  match Nat.beq i j with
  | true=>some 0
  | false=>
   match threeIntFast w1 z3_1 z3 p2_1 p2 0 i j && threeIntFast w1'6 z3'1 z3' p2'61 p2'6 6 i j with
   | true=>some (Nat.div (gridSum6D3 w1 aw21 z p2 w1' aw21' z' p2' i j A0 Aneg B) (Nat.mul 240 d))
   | false=>none
 | i,k :: ks=>
  match Nat.beq i j with
  | true=>some 0
  | false=>
   match threeIntFast w1 z3_1 z3 p2_1 p2 0 i j && threeIntFast w1'6 z3'1 z3' p2'61 p2'6 6 i j with
   | true=>some (Nat.div (gridSum6D3 w1 aw21 z p2 w1' aw21' z' p2' i j A0 Aneg B) (Nat.mul 240 d))
   | false=>
    match Nat.ble (Nat.add i 1) k && Nat.ble (Nat.add k 1) j with
    | true=>
     match threeIntFast w1 z3_1 z3 p2_1 p2 0 i k && threeIntFast w1'6 z3'1 z3' p2'61 p2'6 6 i k with
     | true=>
      match splitD3Fast w1 aw21 z z3 z3_1 p2 p2_1 w1' w1'6 aw21' z' z3' z3'1 p2' p2'6 p2'61 j A0 Aneg B d k ks with
      | some v=>some (Nat.add (Nat.div (gridSum6D3 w1 aw21 z p2 w1' aw21' z' p2' i k A0 Aneg B) (Nat.mul 240 d)) v)
      | none=>none
     | false=>none
    | false=>splitD3Fast w1 aw21 z z3 z3_1 p2 p2_1 w1' w1'6 aw21' z' z3' z3'1 p2' p2'6 p2'61 j A0 Aneg B d i ks


private def fullD3Fast(w1 aw21 z z3 z3_1 p2 p2_1 w1' w1'6 aw21' z' z3' z3'1 p2' p2'6 p2'61:ℕ)
  (cuts:List ℕ)(st s i x:ℕ):List Node→Option ℕ
 | []=>splitD3Fast w1 aw21 z z3 z3_1 p2 p2_1 w1' w1'6 aw21' z' z3' z3'1 p2' p2'6 p2'61 w1 x 0 0 1 s cuts
 | ⟨j0,y⟩ :: xs=>
  let j:=Nat.mul st j0
  let j1:=Nat.add j 1
  let m1:=match Nat.ble w1 j1 with | true=>w1 | false=>j1
  let r:=match Nat.ble s m1 with | true=>m1 | false=>s
  match Nat.ble (Nat.add i 1) j with
  | true=>
   let s1:=match Nat.ble s i with | true=>i | false=>s
   let mid:=match Nat.ble r s1 with | true=>r | false=>s1
   let d:=Nat.sub j i
   let b:=Nat.sub y x
   match splitD3Fast w1 aw21 z z3 z3_1 p2 p2_1 w1' w1'6 aw21' z' z3' z3'1 p2' p2'6 p2'61 mid x 0 0 1 s cuts,
      splitD3Fast w1 aw21 z z3 z3_1 p2 p2_1 w1' w1'6 aw21' z' z3' z3'1 p2' p2'6 p2'61 r (Nat.mul x d) (Nat.mul i b) b d mid cuts,
      fullD3Fast w1 aw21 z z3 z3_1 p2 p2_1 w1' w1'6 aw21' z' z3' z3'1 p2' p2'6 p2'61 cuts st r j y xs with
   | some v1,some v2,some v3=>some (Nat.add (Nat.add v1 v2) v3)
   | _,_,_=>none
  | false=>none

-- r = 2 pure-Nat cardD checker (single even residue r = i % 2!)
private def clearVol2C(a w z p2 q t:ℕ):ℕ:=
 match Nat.ble q t with
 | false=>0
 | true=>
  let u:=Nat.sub t q
  match Nat.ble u w && Nat.beq (Nat.mod u 2) 0 && Nat.ble u p2 with
  | false=>0
  | true=>
   let m:=Nat.sub w u
   let u2:=Nat.div u 2
   let h:=Nat.sub a u2
   let mz:=match Nat.ble z u2 with | true=>z | false=>u2
   let n:=Nat.add (match Nat.ble m mz with | true=>m | false=>mz) 1
   let pos:=Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul 6 h) m) (Nat.mul 9 h)) 7) (Nat.mul (Nat.mul 3 n) m)
   let neg:=Nat.add (Nat.add (Nat.mul n n) (Nat.mul (Nat.mul 3 n) h)) (Nat.mul (Nat.mul 3 m) m)
   Nat.mul n (Nat.sub pos neg)


private def evalPt2(a w z p2 a' w' z' p2' A0 Aneg B t:ℕ):ℕ:=
 Nat.mul (Nat.sub (clearVol2C a w z p2 0 t) (clearVol2C a' w' z' p2' 4 t))
     (Nat.sub (Nat.add A0 (Nat.mul B t)) Aneg)

private def gridSum2D2(a w z p2 a' w' z' p2' i j A0 Aneg B:ℕ):ℕ:=
 let len:=Nat.sub j i
 let r:=Nat.mod i 2
 let n:=Nat.div (Nat.sub (Nat.add len 1) r) 2
 let ir:=Nat.add i r
 quadNat6 (fun k=>
  evalPt2 a w z p2 a' w' z' p2' A0 Aneg B (Nat.add ir (Nat.mul 2 k))) n

private def twoIntF(w z p q i j:ℕ):Bool:=
 let qp2_1:=Nat.add (Nat.add q (Nat.mul 2 p)) 1
 let qz2:=Nat.add q (Nat.mul 2 z)
 let qz2_1:=Nat.add qz2 1
 let qw:=Nat.add q w
 let qw1:=Nat.add qw 1
 Nat.ble j q || Nat.ble qp2_1 i ||
 (Nat.ble q i && Nat.ble j qp2_1 &&
  (Nat.ble j qz2_1 ||
   (Nat.ble qz2 i && Nat.ble (Nat.add j z) qw1) ||
   Nat.ble qw (Nat.add i z)))


private def splitD2Fast(a w z p p2 a' w' z' p' p2' j A0 Aneg B d:ℕ):
  ℕ→ List ℕ→Option ℕ
 | i,[]=>
  match Nat.beq i j with
  | true=>some 0
  | false=>
   match twoIntF w z p 0 i j && twoIntF w' z' p' 4 i j with
   | true=>some (Nat.div (gridSum2D2 a w z p2 a' w' z' p2' i j A0 Aneg B) (Nat.mul 720 d))
   | false=>none
 | i,k :: ks=>
  match Nat.beq i j with
  | true=>some 0
  | false=>
   match twoIntF w z p 0 i j && twoIntF w' z' p' 4 i j with
   | true=>some (Nat.div (gridSum2D2 a w z p2 a' w' z' p2' i j A0 Aneg B) (Nat.mul 720 d))
   | false=>
    match Nat.ble (Nat.add i 1) k && Nat.ble (Nat.add k 1) j with
    | true=>
     match twoIntF w z p 0 i k && twoIntF w' z' p' 4 i k with
     | true=>
      match splitD2Fast a w z p p2 a' w' z' p' p2' j A0 Aneg B d k ks with
      | some v=>some (Nat.add (Nat.div (gridSum2D2 a w z p2 a' w' z' p2' i k A0 Aneg B) (Nat.mul 720 d)) v)
      | none=>none
     | false=>none
    | false=>splitD2Fast a w z p p2 a' w' z' p' p2' j A0 Aneg B d i ks



private def fullD2Fast(a w z p p2 a' w' z' p' p2':ℕ)(cuts:List ℕ)(st s i x:ℕ):
  List Node→Option ℕ
 | []=>splitD2Fast a w z p p2 a' w' z' p' p2' (Nat.add w 1) x 0 0 1 s cuts
 | ⟨j0,y⟩ :: xs=>
  let w1:=Nat.add w 1
  let j:=Nat.mul st j0
  let j1:=Nat.add j 1
  let m1:=match Nat.ble w1 j1 with | true=>w1 | false=>j1
  let r:=match Nat.ble s m1 with | true=>m1 | false=>s
  match Nat.ble (Nat.add i 1) j with
  | true=>
   let s1:=match Nat.ble s i with | true=>i | false=>s
   let mid:=match Nat.ble r s1 with | true=>r | false=>s1
   let d:=Nat.sub j i
   let b:=Nat.sub y x
   match splitD2Fast a w z p p2 a' w' z' p' p2' mid x 0 0 1 s cuts,
      splitD2Fast a w z p p2 a' w' z' p' p2' r (Nat.mul x d) (Nat.mul i b) b d mid cuts,
      fullD2Fast a w z p p2 a' w' z' p' p2' cuts st r j y xs with
   | some v1,some v2,some v3=>some (Nat.add (Nat.add v1 v2) v3)
   | _,_,_=>none
  | false=>none

def cardDCheckFast(b a w z p r c:ℕ)(cuts:List ℕ)(st i x:ℕ)(xs:List Node):Bool:=
 let a':=Nat.sub a b
 let w':=Nat.sub w 6
 let z':=Nat.sub z 2
 let p':=Nat.sub p r
 let p2:=Nat.mul 2 p
 let p2':=Nat.mul 2 p'
 let res:=
  match Nat.beq r 2 with
  | true=>fullD2Fast a w z p p2 a' w' z' p' p2' cuts st 0 (Nat.mul st i) x xs
  | false=>
   let w1:=Nat.add w 1
   let aw21:=Nat.sub (Nat.add (Nat.mul 2 a) 1) w
   let z3:=Nat.mul 3 z
   let z3_1:=Nat.add z3 1
   let p2_1:=Nat.add p2 1
   let w1':=Nat.add w' 1
   let w1'6:=Nat.add w1' 6
   let aw21':=Nat.sub (Nat.add (Nat.mul 2 a') 1) w'
   let z3':=Nat.add 6 (Nat.mul 3 z')
   let z3'1:=Nat.add z3' 1
   let p2'6:=Nat.add 6 p2'
   let p2'61:=Nat.add p2'6 1
   fullD3Fast w1 aw21 z z3 z3_1 p2 p2_1 w1' w1'6 aw21' z' z3' z3'1 p2' p2'6 p2'61 cuts st 0 (Nat.mul st i) x xs
 match res with
 | none=>false
 | some v=>Nat.ble v c






def MixedLin(b u a w l e t r:ℕ):=
 ∃(k:ℕ) (y:ℚ),3*t<4*(k+1)∧y<r+1∧(Offer b u a w l e k y∨OfferF b u a w l e k y)

structure CardM(b u a w l e c:ℕ):Prop extends Basics b u a w l e where
 supply:∃r:ℕ→ℕ,
  (∑t∈range (w+1),incrementLin a w b u 3 t*r t)≤c ∧
   ∀t≤w,MixedLin b u a w l e t (r t)


end Aster71.Swell
end
end BevelCards
end
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable{E Φ:Type} [Field E][Field Φ][Algebra E Φ]
 {S T U V W A B:Submodule E Φ}{f g h:Polynomial Φ}
 {a b c d e i j k l m n p q r s t:ℕ}
 {x y z:Φ}

variable{v:Scale Φ}{q₀ q₁ μ η α β γ ω τ κ r₀:ℚ}{δ:Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable{φ:MvPolynomial Coord E →ₐ[E] Φ}{u:Coord→E}
 {P Q H:MvPolynomial Coord E}
 {D:Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable{w₁ w₂:Coord→ℕ}{w w':ℕ}{B₀:Box Coord}

open Koala73.Protocol
open Layers Census

variable{ι:Coord}{ν:Coord →₀ ℕ}

variable{d₀:Derivation ℤ E E}{D₀ δ₀ η₀:Derivation ℤ Φ Φ}

variable{family:Family}{J:K→ Coord→E}{I₀:Finset K}{ξ:K →+* E}
  {B₁:Box Coord}{u₀:E}{b₀ u₁:ℕ}{r₁:Rate}{basis:family.Basis}

open Tests
variable{k₀:Type} [Field k₀][Algebra (Polynomial k₀) E]
 [IsFractionRing (Polynomial k₀) E][Infinite E][CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem selectD{z₀ p₀ r₂:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
  (hM:r₂=2∨r₂=3)(hW:DoubleCut.spanIndex r₂ H=2*r₂)(h₆:u₁=6)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:u₁*n<6*radius u₁*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((cash b u₁:ℚ)+18)<shared l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ (radius u₁):=by
  rw[h₆]
  exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hu':6*n<6*radius u₁*(k+1):=by simpa only[h₆] using hu
 have hguard:=Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
 have hfull:h∈Banner.roof φ l a w (w+1):=by
  refine(Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
  intro F hF
  refine Banner.tail_mem.mpr fun x hx=> ?_
  obtain⟨h1,h2,_,_,_⟩:=DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
  refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
  rw[Banner.tail_eq]
  rw[Contact.ord_eq] at h2
  omega
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.combined hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk hτ hguard
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectDF{z₀ p₀ r₂:ℕ}(hh:Full family J H b u₁ I₀)(g:Concrete k₀ family J)
  (hn:income b u₁<I₀.card)(hx:floorCash u₁≤cash b u₁)
  (hp:core b u₁)(hr:ShortEq k₀ H)
  (hφ:Banner.principal φ H)(hf:Fractions φ.toRingHom)
  (ρ:K→+*k₀)(h₀:h≠0)(hroof:h∈DoubleCut.roofC φ l a w z₀ p₀ r₂ (n+1))
  (hM:r₂=2∨r₂=3)(hW:DoubleCut.spanIndex r₂ H=2*r₂)(h₆:u₁=6)
  (hsmall:b*a<2130706433)(hl:l<18000000)
  (hμ:0<μ)(hk₀:0<k)(hk:(k:ℚ)<τ)(hτ:τ≤l)
  (hu:u₁*n<6*radius u₁*(k+1))
  (hslant:∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h):
  1000000*((cash b u₁:ℚ)+18)<sharpened l k μ τ (price b u₁ a w)
   (price b u₁ (b-1) (u₁-2)):=by
 let _:CharP Φ 2130706433:=charP_of_injective_ringHom (algebraMap E Φ).injective _
 have hsep:φ (pderiv 3 H)≠0:=fun he=>
  partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
 obtain⟨δ,hd⟩:=has_shift hφ hf g.d
 obtain⟨B,v,hB,hSet⟩:=regular hh g hn hx hp hr hφ hf
 have hv:Plane.Multiplicity φ δ (radius u₁):=by
  rw[h₆]
  exact Plane.single φ δ
 have hb:H.totalDegree<2130706433:=hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
 rw[←hh.degree] at hsmall
 have hu':6*n<6*radius u₁*(k+1):=by simpa only[h₆] using hu
 have hguard:=Plane.pair_guarded hφ hf hsep hd hb hsmall hv hu' h₀ hroof hM hW
 have hfull:h∈Banner.roof φ l a w (w+1):=by
  refine(Banner.palette_mono le_rfl (Submodule.map_mono ?_)) hroof
  intro F hF
  refine Banner.tail_mem.mpr fun x hx=> ?_
  obtain⟨h1,h2,_,_,_⟩:=DoubleCut.strip_memC.mp (DoubleCut.tail_memC.mp hF x hx)
  refine Banner.strip_mem.mpr ⟨h1,h2,?_⟩
  rw[Banner.tail_eq]
  rw[Contact.ord_eq] at h2
  omega
 obtain⟨_,_,hu₀,_,_,_,hs,ht,_⟩:=bounds hp
 let ζ:K →+* E:=(lifted E).comp ρ
 have hz:∀z,g.d (ζ z)=0:=fun _=>g.properties.deriv.constant _
 have hsum:=hSet.facet hf hd ζ.injective hz
  (fun z he=>g.jets.aligned z (hh.inside (mem_filter.mp he).1))
  le_rfl (show u₁-3+1≤u₁-2 by omega) h₀ hfull (hl.trans (by decide)) hμ hk₀ hk hτ hguard
  hslant
 rw[hB.price_eq,hB.price_eq] at hsum
 exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum



end Aster71.Swell
end
end
