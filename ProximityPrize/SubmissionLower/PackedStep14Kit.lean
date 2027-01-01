import ProximityPrize.SubmissionLower.EightLinearCheck
import ProximityPrize.SubmissionLower.QuickOrdinary
import ProximityPrize.SubmissionLower.RowBounds
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
namespace Aster71.Step14.CoverPack
open Bevel
-- Each knot stores a 20-bit abscissa followed by a 31-bit ordinate.
def knots:ℕ→ℕ→ List Swell.Node
 | 0,_=>[]
 | n+1,v=>⟨v%1048576,(v/1048576)%2147483648⟩ :: knots n (v/2251799813685248)
-- The fourteen fields below precede the nodes for the fast and slow grids.
-- They encode a,w,z,p,R,l,d,c,alt,cut and the two origins and lengths.
def sh(v:ℕ):Sheet:=
 let n:=(v/509258994083621521567111422102344540262867098416484062659035112338595324940834176545849344)%256
 let m:=(v/34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861184)%64
 let r:=v/2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115776
 ⟨(v/1)%4194304,(v/4194304)%1048576,(v/4398046511104)%1048576,(v/4611686018427387904)%1048576,(v/4835703278458516698824704)%524288,(v/2535301200456458802993406410752)%33554432,(v/85070591730234615865843651857942052864)%65536,(v/5575186299632655785383929568162090376495104)%309485009821345068724781056,(v/1725436586697640946858688965569256363112777243042596638790631055949824)%8388608,(v/14474011154664524427946373126085988481658748083205070504932198000989141204992)%262144,
  ⟨(v/3794275180128377091639574036764685364535950857523710002444946112771297432041422848)%134217728,knots n r⟩,⟨(v/130370302485407109521180524058200202307293977194619920040712988758680403184853549195737432064)%268435456,knots m (r/(2251799813685248^n))⟩⟩
-- A row begins with the upper endpoint, trim, stride, charge and order.
-- The previous endpoint supplies the lower bound. The variable tail stores
-- the excess over the minimum level, the wage and any explicit grant pair.
def window(T:Stipend)(b h i a v:ℕ):Window:=
 let j:=v%4194304
 let y:=(v/4194304)%524288
 let e:=(v/2199023255552)%65536
 let c:=(v/144115188075855872)%604462909807314587353088
 let M:=(v/87112285931760246646623899502532662132736)%32
 let t:=v/2787593149816327892691964784081045188247552
 let w:=if t%2=0 then t/2 else t/4194304
 let d:=if t%2=0 then 0 else (t/2)%2097152
 let m:=(e*(j+47215-h)+j+131071*(a-b)+178285)/178286-1+d
 let B:=w%1180591620717411303424
 let p:=w/1180591620717411303424
 let C:=if p=0 then (T.floorAt M-Vault.level M j)*B/262144 else (p-1)%4722366482869645213696
 let decayAmount:=if p=0 then (T.depthAt M*B+262143)/262144 else (p-1)/4722366482869645213696
 ⟨i,j,y,m,e,c,M,B,C,decayAmount⟩
def expand(T:Stipend)(b h:ℕ):ℕ→ List (Sheet×ℕ)→ List (Sheet×Window)
 | _,[]=>[]
 | i,(s,v)::xs=>(s,window T b h i s.a v)::expand T b h (v%4194304+1) xs
-- Repeated sheets within a block are written once per run.
def prependRows(s:Sheet)(rest:List (Sheet×ℕ)):List ℕ→ List (Sheet×ℕ)
 | []=>rest
 | v::vs=>(s,v)::prependRows s rest vs
def readRows:List (Sheet×List ℕ)→ List (Sheet×ℕ)
 | []=>[]
 | (s,vs)::rs=>prependRows s (readRows rs) vs
end Aster71.Step14.CoverPack
end
section
noncomputable section
namespace Aster71.Biv.Tariff18
set_option maxHeartbeats 9000000
set_option maxRecDepth 30000
-- On the upper region the first term is quadratic in the height.
def coefficients(q:ℕ):ℕ→ℕ×ℕ×ℕ
 | 0=>((((2880*q+82800)*q+793200)*q+2532000),((((15840*q+595680)*q+8395440)*q+52557360)*q+123309600),(((((38592*q+1817520)*q+34229120)*q+322224720)*q+1516248448)*q+2853132480))
 | 1=>((((2880*q+84240)*q+821040)*q+2666400),((((15840*q+606240)*q+8695920)*q+55405200)*q+132300000),(((((38592*q+1849680)*q+35451520)*q+339642480)*q+1626514688)*q+3114818880))
 | 2=>((((2880*q+85680)*q+849360)*q+2805600),((((15840*q+616800)*q+9001680)*q+58354800)*q+141780000),(((((38592*q+1881840)*q+36695360)*q+357678960)*q+1742730208)*q+3395566080))
 | 3=>((((2880*q+87120)*q+878160)*q+2949600),((((15840*q+627360)*q+9312720)*q+61407120)*q+151759200),(((((38592*q+1914000)*q+37960640)*q+376341840)*q+1865044768)*q+3696103680))
 | 4=>((((2880*q+88560)*q+907440)*q+3098400),((((15840*q+637920)*q+9629040)*q+64564080)*q+162256800),(((((38592*q+1946160)*q+39247360)*q+395643600)*q+1993704128)*q+4017641280))
 | 5=>((((2880*q+90000)*q+937200)*q+3252000),((((15840*q+648480)*q+9950640)*q+67826640)*q+173282400),(((((38592*q+1978320)*q+40555520)*q+415591920)*q+2128861888)*q+4360946880))
 | _=>(0,0,0)
def linearPart(q i m:ℕ):Note:=
 match coefficients q i with
 | (x,y,z)=>(x*m*m+z,y*m)
def tailPart(d:ℕ):Note:=
 let f:=(((d+15)*d+70)*d+90)*d*d
 let t:=d%4
 (f,if t=0 then 56*d else if t=2 then 56*d+120 else 71*d+105)
def fastCost(a w m:ℕ):ℕ:=
 let r:=w/6
 let d:=w+m-a
 let x:=if 9≤r∧w<3*(m/4) then linearPart (r-9) (w%6) m else amplify 960 (evalMain m w)
 let y:=if 36≤d∧d<3*r then tailPart d else amplify 960 (evalTail w d)
 asNat (blend x (invert y))/960
private theorem c2_1(q:ℕ):(((q+1)*(q+2)/2:ℕ):ℚ)=(q+1)*(q+2)/2:=by
 have hv:2∣(q+1)*(q+2):=by
  convert Nat.factorial_dvd_ascFactorial (q+1) 2 using 1 <;> norm_num [Nat.ascFactorial,Nat.factorial] <;> ring
 rw [Nat.cast_div_charZero hv]
 push_cast <;> rfl
private theorem c3_8(q:ℕ):(((q+8)*(q+9)*(q+10)/6:ℕ):ℚ)=(q+8)*(q+9)*(q+10)/6:=by
 have hv:6∣(q+8)*(q+9)*(q+10):=by
  convert Nat.factorial_dvd_ascFactorial (q+8) 3 using 1 <;> norm_num [Nat.ascFactorial,Nat.factorial] <;> ring
 rw [Nat.cast_div_charZero hv]
 push_cast <;> rfl
private theorem c3_9(q:ℕ):(((q+9)*(q+10)*(q+11)/6:ℕ):ℚ)=(q+9)*(q+10)*(q+11)/6:=by
 have hv:6∣(q+9)*(q+10)*(q+11):=by
  convert Nat.factorial_dvd_ascFactorial (q+9) 3 using 1 <;> norm_num [Nat.ascFactorial,Nat.factorial] <;> ring
 rw [Nat.cast_div_charZero hv]
 push_cast <;> rfl
private theorem c3_10(q:ℕ):(((q+10)*(q+11)*(q+12)/6:ℕ):ℚ)=(q+10)*(q+11)*(q+12)/6:=by
 have hv:6∣(q+10)*(q+11)*(q+12):=by
  convert Nat.factorial_dvd_ascFactorial (q+10) 3 using 1 <;> norm_num [Nat.ascFactorial,Nat.factorial] <;> ring
 rw [Nat.cast_div_charZero hv]
 push_cast <;> rfl
private theorem c4_7(q:ℕ):(((q+7)*(q+8)*(q+9)*(q+10)/24:ℕ):ℚ)=(q+7)*(q+8)*(q+9)*(q+10)/24:=by
 have hv:24∣(q+7)*(q+8)*(q+9)*(q+10):=by
  convert Nat.factorial_dvd_ascFactorial (q+7) 4 using 1 <;> norm_num [Nat.ascFactorial,Nat.factorial] <;> ring
 rw [Nat.cast_div_charZero hv]
 push_cast <;> rfl
private theorem c4_8(q:ℕ):(((q+8)*(q+9)*(q+10)*(q+11)/24:ℕ):ℚ)=(q+8)*(q+9)*(q+10)*(q+11)/24:=by
 have hv:24∣(q+8)*(q+9)*(q+10)*(q+11):=by
  convert Nat.factorial_dvd_ascFactorial (q+8) 4 using 1 <;> norm_num [Nat.ascFactorial,Nat.factorial] <;> ring
 rw [Nat.cast_div_charZero hv]
 push_cast <;> rfl
private theorem c4_9(q:ℕ):(((q+9)*(q+10)*(q+11)*(q+12)/24:ℕ):ℚ)=(q+9)*(q+10)*(q+11)*(q+12)/24:=by
 have hv:24∣(q+9)*(q+10)*(q+11)*(q+12):=by
  convert Nat.factorial_dvd_ascFactorial (q+9) 4 using 1 <;> norm_num [Nat.ascFactorial,Nat.factorial] <;> ring
 rw [Nat.cast_div_charZero hv]
 push_cast <;> rfl
private theorem c4_10(q:ℕ):(((q+10)*(q+11)*(q+12)*(q+13)/24:ℕ):ℚ)=(q+10)*(q+11)*(q+12)*(q+13)/24:=by
 have hv:24∣(q+10)*(q+11)*(q+12)*(q+13):=by
  convert Nat.factorial_dvd_ascFactorial (q+10) 4 using 1 <;> norm_num [Nat.ascFactorial,Nat.factorial] <;> ring
 rw [Nat.cast_div_charZero hv]
 push_cast <;> rfl
private theorem c5_6(q:ℕ):(((q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120:ℕ):ℚ)=(q+6)*(q+7)*(q+8)*(q+9)*(q+10)/120:=by
 have hv:120∣(q+6)*(q+7)*(q+8)*(q+9)*(q+10):=by
  convert Nat.factorial_dvd_ascFactorial (q+6) 5 using 1 <;> norm_num [Nat.ascFactorial,Nat.factorial] <;> ring
 rw [Nat.cast_div_charZero hv]
 push_cast <;> rfl
private theorem c5_7(q:ℕ):(((q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120:ℕ):ℚ)=(q+7)*(q+8)*(q+9)*(q+10)*(q+11)/120:=by
 have hv:120∣(q+7)*(q+8)*(q+9)*(q+10)*(q+11):=by
  convert Nat.factorial_dvd_ascFactorial (q+7) 5 using 1 <;> norm_num [Nat.ascFactorial,Nat.factorial] <;> ring
 rw [Nat.cast_div_charZero hv]
 push_cast <;> rfl
private theorem c5_8(q:ℕ):(((q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120:ℕ):ℚ)=(q+8)*(q+9)*(q+10)*(q+11)*(q+12)/120:=by
 have hv:120∣(q+8)*(q+9)*(q+10)*(q+11)*(q+12):=by
  convert Nat.factorial_dvd_ascFactorial (q+8) 5 using 1 <;> norm_num [Nat.ascFactorial,Nat.factorial] <;> ring
 rw [Nat.cast_div_charZero hv]
 push_cast <;> rfl
private theorem c5_9(q:ℕ):(((q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120:ℕ):ℚ)=(q+9)*(q+10)*(q+11)*(q+12)*(q+13)/120:=by
 have hv:120∣(q+9)*(q+10)*(q+11)*(q+12)*(q+13):=by
  convert Nat.factorial_dvd_ascFactorial (q+9) 5 using 1 <;> norm_num [Nat.ascFactorial,Nat.factorial] <;> ring
 rw [Nat.cast_div_charZero hv]
 push_cast <;> rfl
private theorem c5_10(q:ℕ):(((q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120:ℕ):ℚ)=(q+10)*(q+11)*(q+12)*(q+13)*(q+14)/120:=by
 have hv:120∣(q+10)*(q+11)*(q+12)*(q+13)*(q+14):=by
  convert Nat.factorial_dvd_ascFactorial (q+10) 5 using 1 <;> norm_num [Nat.ascFactorial,Nat.factorial] <;> ring
 rw [Nat.cast_div_charZero hv]
 push_cast <;> rfl
private theorem main0(n q i:ℕ)(hi:i<6):
 tone (linearPart q i (4*n+0))=960*tone (
   blend (amplify (chooseFast 2 n) (nbz1 (q+9) i))
   (blend (amplify (chooseFast 1 n) (nbz2 (q+9) i))
   (blend (amplify (chooseFast 0 n) (nbz3 (q+9) i)) quiet))):=by
 apply Int.cast_injective (α:=ℚ)
 interval_cases i <;>
  simp only [linearPart,coefficients,chooseFast,nbz1,nbz2,nbz3,tone,blend,amplify,quiet,
    Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] <;>
  simp only [Nat.cast_mul,Nat.cast_add,
    c2_1,c3_8,c3_9,c3_10,c4_7,c4_8,c4_9,c4_10,c5_6,c5_7,c5_8,c5_9,c5_10,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] <;> ring
private theorem main1(n q i:ℕ)(hi:i<6):
 tone (linearPart q i (4*n+1))=960*tone (
   blend (amplify (chooseFast 2 n) (nbz4 (q+9) i))
   (blend (amplify (chooseFast 1 n) (nbz5 (q+9) i))
   (blend (amplify (chooseFast 0 n) (nbz6 (q+9) i)) quiet))):=by
 apply Int.cast_injective (α:=ℚ)
 interval_cases i <;>
  simp only [linearPart,coefficients,chooseFast,nbz4,nbz5,nbz6,tone,blend,amplify,quiet,
    Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] <;>
  simp only [Nat.cast_mul,Nat.cast_add,
    c2_1,c3_8,c3_9,c3_10,c4_7,c4_8,c4_9,c4_10,c5_6,c5_7,c5_8,c5_9,c5_10,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] <;> ring
private theorem main2(n q i:ℕ)(hi:i<6):
 tone (linearPart q i (4*n+2))=960*tone (
   blend (amplify (chooseFast 2 n) (nbz7 (q+9) i))
   (blend (amplify (chooseFast 1 n) (nbz8 (q+9) i))
   (blend (amplify (chooseFast 0 n) (nbz9 (q+9) i)) quiet))):=by
 apply Int.cast_injective (α:=ℚ)
 interval_cases i <;>
  simp only [linearPart,coefficients,chooseFast,nbz7,nbz8,nbz9,tone,blend,amplify,quiet,
    Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] <;>
  simp only [Nat.cast_mul,Nat.cast_add,
    c2_1,c3_8,c3_9,c3_10,c4_7,c4_8,c4_9,c4_10,c5_6,c5_7,c5_8,c5_9,c5_10,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] <;> ring
private theorem main3(n q i:ℕ)(hi:i<6):
 tone (linearPart q i (4*n+3))=960*tone (
   blend (amplify (chooseFast 2 n) (nbA0 (q+9) i))
   (blend (amplify (chooseFast 1 n) (nbA1 (q+9) i))
   (blend (amplify (chooseFast 0 n) (nbA2 (q+9) i)) quiet))):=by
 apply Int.cast_injective (α:=ℚ)
 interval_cases i <;>
  simp only [linearPart,coefficients,chooseFast,nbA0,nbA1,nbA2,tone,blend,amplify,quiet,
    Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] <;>
  simp only [Nat.cast_mul,Nat.cast_add,
    c2_1,c3_8,c3_9,c3_10,c4_7,c4_8,c4_9,c4_10,c5_6,c5_7,c5_8,c5_9,c5_10,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] <;> ring
private theorem tailFirst(q i:ℕ)(hi:i<4):
 tone (tailPart (4*(q+9)+i))=960*tone (na1J (q+9) i):=by
 have hh:(4*(q+9)+i)%4=i:=by omega
 unfold tailPart
 simp only [hh]
 apply Int.cast_injective (α:=ℚ)
 interval_cases i <;>
  simp only [na1J,tone,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat] <;>
  norm_num only [ite_true,ite_false,Nat.cast_mul,Nat.cast_add,c5_6,c5_7,c5_8,c5_9,c5_10,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] <;> ring
private theorem scaledMain(w m:ℕ)(h:9≤w/6∧w<3*(m/4)):
 tone (linearPart (w/6-9) (w%6) m)=960*tone (evalMain m w):=by
 obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le' h.1
 have hi:w%6<6:=by omega
 have hg : ¬3*(m/4)≤w:=by omega
 have hf : ¬4*(m/4)≤w:=by omega
 have hm:m=4*(m/4)+m%4:=by omega
 have hk:m%4<4:=by omega
 unfold evalMain
 generalize m%4=k at hm hk ⊢
 interval_cases k
 · have e:=main0 (m/4) q (w%6) hi
   rw [←hm] at e
   simp only [evalMain0,zero_mul,Nat.zero_le,if_true,Nat.sub_zero,if_neg hg,if_neg hf,hq]
   exact e
 · have e:=main1 (m/4) q (w%6) hi
   rw [←hm] at e
   simp only [evalMain1,zero_mul,Nat.zero_le,if_true,Nat.sub_zero,if_neg hg,if_neg hf,hq]
   exact e
 · have e:=main2 (m/4) q (w%6) hi
   rw [←hm] at e
   simp only [evalMain2,zero_mul,Nat.zero_le,if_true,Nat.sub_zero,if_neg hg,if_neg hf,hq]
   exact e
 · have e:=main3 (m/4) q (w%6) hi
   rw [←hm] at e
   simp only [evalMain3,zero_mul,Nat.zero_le,if_true,Nat.sub_zero,if_neg hg,if_neg hf,hq]
   exact e
private theorem scaledTail(w d:ℕ)(h:36≤d∧d<3*(w/6)):
 tone (tailPart d)=960*tone (evalTail w d):=by
 obtain ⟨q,hq⟩:=Nat.exists_eq_add_of_le' (show 9≤d/4 by omega)
 have he:d=4*(q+9)+d%4:=by omega
 have e:=tailFirst q (d%4) (by omega)
 rw [←he] at e
 have h3 : ¬3*(w/6)≤d:=by omega
 have h4 : ¬4*(w/6)≤d:=by omega
 have h8 : ¬8*(w/6)≤d:=by omega
 have h9 : ¬9*(w/6)≤d:=by omega
 have h12 : ¬12*(w/6)≤d:=by omega
 have hs(n:ℕ)(v:Note):tone (blend (amplify (chooseFast 0 n) v) quiet)=tone v:=by
  simp [chooseFast]
 have hk:w%6<6:=by omega
 unfold evalTail
 generalize w%6=k at hk ⊢
 interval_cases k
 · simp only [evalTail0,zero_mul,Nat.zero_le,if_true,Nat.sub_zero,hq,if_neg h3,if_neg h4,if_neg h8,if_neg h9,if_neg h12]
   exact e.trans (congrArg (fun u:ℤ=>960*u) (hs (w/6) (na1J (q+9) (d%4)))).symm
 · simp only [evalTail1,zero_mul,Nat.zero_le,if_true,Nat.sub_zero,hq,if_neg h3,if_neg h4,if_neg h8,if_neg h9,if_neg h12]
   exact e.trans (congrArg (fun u:ℤ=>960*u) (hs (w/6) (na1J (q+9) (d%4)))).symm
 · simp only [evalTail2,zero_mul,Nat.zero_le,if_true,Nat.sub_zero,hq,if_neg h3,if_neg h4,if_neg h8,if_neg h9,if_neg h12]
   exact e.trans (congrArg (fun u:ℤ=>960*u) (hs (w/6) (na1J (q+9) (d%4)))).symm
 · simp only [evalTail3,zero_mul,Nat.zero_le,if_true,Nat.sub_zero,hq,if_neg h3,if_neg h4,if_neg h8,if_neg h9,if_neg h12]
   exact e.trans (congrArg (fun u:ℤ=>960*u) (hs (w/6) (na1J (q+9) (d%4)))).symm
 · simp only [evalTail4,zero_mul,Nat.zero_le,if_true,Nat.sub_zero,hq,if_neg h3,if_neg h4,if_neg h8,if_neg h9,if_neg h12]
   exact e.trans (congrArg (fun u:ℤ=>960*u) (hs (w/6) (na1J (q+9) (d%4)))).symm
 · simp only [evalTail5,zero_mul,Nat.zero_le,if_true,Nat.sub_zero,hq,if_neg h3,if_neg h4,if_neg h8,if_neg h9,if_neg h12]
   exact e.trans (congrArg (fun u:ℤ=>960*u) (hs (w/6) (na1J (q+9) (d%4)))).symm
private theorem scaled_eq (x y:Note)(h:tone x=960*tone y):
  asNat x/960=asNat y:=by
 unfold asNat
 have hx:x.1-x.2=960*(y.1-y.2):=by
   unfold tone at h
   omega
 rw [hx,Nat.mul_div_cancel_left _ (by decide:0<960)]
theorem fastCost_eq:fastCost=costFast:=by
 funext a w m
 let d:=w+m-a
 unfold fastCost costFast
 apply scaled_eq
 rw [tone_blend,tone_invert,tone_blend,tone_invert]
 have h₁:tone (if 9≤w/6∧w<3*(m/4) then linearPart (w/6-9) (w%6) m else amplify 960 (evalMain m w)) =
    960*tone (evalMain m w):=by
  split
  · exact scaledMain _ _ ‹_›
  · simp [tone_amplify]
 have h₂:tone (if 36≤d∧d<3*(w/6) then tailPart d else amplify 960 (evalTail w d)) =
    960*tone (evalTail w d):=by
  split
  · exact scaledTail _ _ ‹_›
  · simp [tone_amplify]
 rw [h₁,h₂]
 ring
end Aster71.Biv.Tariff18
end
set_option linter.all false
set_option Elab.async false
namespace Aster71.Biv.Tariff18
private theorem tail_zero (w:ℕ)(h:0<w/6):evalTail w 0=quiet:=by
 have h3 : ¬3*(w/6)≤0:=by omega
 have h4 : ¬4*(w/6)≤0:=by omega
 have h8 : ¬8*(w/6)≤0:=by omega
 have h9 : ¬9*(w/6)≤0:=by omega
 have h12 : ¬12*(w/6)≤0:=by omega
 have hk:w%6<6:=by omega
 unfold evalTail
 generalize w%6=k at hk ⊢
 interval_cases k <;>
  simp only [evalTail0,evalTail1,evalTail2,evalTail3,evalTail4,evalTail5,zero_mul,
    Nat.zero_le,if_true,Nat.sub_zero,if_neg h3,if_neg h4,if_neg h8,if_neg h9,if_neg h12] <;> rfl
def swift(a w m:ℕ):ℕ:=
 TicketCost18.atom a fun a=>TicketCost18.atom w fun w=>TicketCost18.atom m fun m=>
 let r:=w/6
 let d:=w+m-a
 let x:=if 9≤r∧w<3*(m/4) then linearPart (r-9) (w%6) m else amplify 960 (evalMain m w)
 let y:=if d=0∧0<r then quiet else if 36≤d∧d<3*r then tailPart d else amplify 960 (TicketCost18.queryTail w d)
 asNat (blend x (invert y))/960
theorem swift_eq:swift=costFast:=by
 rw[←fastCost_eq]
 funext a w m
 unfold swift fastCost
 simp only[show ∀(n:ℕ)(f:ℕ→ℕ),TicketCost18.atom n f=f n from fun _ _=>rfl,TicketCost18.queryTail_eq]
 by_cases h:w+m-a=0∧0<w/6
 · rw[if_pos h,h.1,tail_zero w h.2,if_neg (by omega:¬(36≤0∧0<3*(w/6)))]
   rfl
 · rw[if_neg h]
end Aster71.Biv.Tariff18
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
namespace Aster71.Hinge
open Finset Contact
variable{a w k p m b u t r j δ:ℕ}
structure HingeSide where
 a:ℕ
 w:ℕ
 n:ℕ
 aSub:ℕ
 C2:ℕ
 C1:ℕ
 C0:ℕ
 D2:ℕ
 D1:ℕ
 D0:ℕ
def makeSide(a w k p:ℕ):HingeSide:=
 let K:=k+1
 let n:=w-3*K
 let t:=Biv.momentN 0 n
 let m1:=Biv.momentN 1 n
 match Nat.ble (2*(p+1)) w with
 | true=>
  let r:=w-2*(p+1)
  let aa:=(r+2)*(r+4)
  let u:=w%2
  let P2:=aa*(40*r+60)
  let P1:=aa*(10*r*r+60*r+60)+u*60*w
  let P0:=aa*(28*r*r*r+97*r*r+20*r*w*w+54*r+30*w*w)
  let N2:=u*60
  let N1:=aa*(40*r*w+60*w)+u*30
  let N0:=aa*(30*r*r*w+60*r*w)+u*15*(2*w*w+6*w+3)
  ⟨a,w,n,a-K,N2,960*K*t+N1,960*K*m1+N0,P2,P1,960*K*((K+n)*t)+P0⟩
 | false=>
  ⟨a,w,n,a-K,0,960*K*t,960*K*m1,0,0,960*K*((K+n)*t)⟩
def evalSide(s:HingeSide)(m:ℕ):ℕ×ℕ:=
 match s with
 | ⟨a,w,n,aSub,C2,C1,C0,D2,D1,D0⟩=>
  (960*Biv.Tariff18.swift a w m+(C2*m+C1)*m+C0,
   960*Biv.Tariff18.swift aSub n m+(D2*m+D1)*m+D0)
theorem evalSide_value(hp:2*p≤w)(m:ℕ):
  ((evalSide (makeSide a w k p) m).1:ℤ)-(evalSide (makeSide a w k p) m).2 =
  80*value a w k p m:=by
 have h80:80*rebate w p m=residualFee w p m:=by
  have h:80*refund w p m=atEnd w p (antiderivative w m):=by
   exact boundary (fun P R=>stepPoly m P R) _ _ (by
    intro P R he
    rw[he]
    push_cast
    unfold stepPoly antiderivative
    ring) hp
  rw[←rebate_eq hp, ←residualFee_eq hp] at h
  exact h
 have hdiff:
   ((evalSide (makeSide a w k p) m).1:ℤ)-(evalSide (makeSide a w k p) m).2 =
   960*Trim.price a w k m-residualFee w p m:=by
  unfold evalSide makeSide Trim.price residualFee
  rw [Biv.Tariff18.swift_eq]
  dsimp only
  by_cases h:2*(p+1)≤w
  · rw[Nat.ble_eq.mpr h,if_pos h]
    dsimp only
    push_cast
    ring
  · have hf:Nat.ble (2*(p+1)) w=false:=by
     cases hq:Nat.ble (2*(p+1)) w
     · rfl
     · exact absurd (Nat.ble_eq.mp hq) h
    rw[hf,if_neg h]
    dsimp only
    push_cast
    ring
 unfold value
 omega
def paySide(a w k p m a' w' k' p' m' fee δ:ℕ):Bool:=
 let f:=evalSide (makeSide a w k p) m
 let g:=evalSide (makeSide a' w' k' p') m'
 Nat.ble (Nat.mul 2 p) w && Nat.ble (Nat.mul 2 p') w' &&
  Nat.ble (Nat.add (Nat.add f.1 g.2) (Nat.mul 960 fee))
   (Nat.add (Nat.add f.2 g.1) (Nat.mul 960 δ))
theorem paySide_sound{a' w' k' p' m' fee:ℕ}
  (h:paySide a w k p m a' w' k' p' m' fee δ=true):
  value a w k p m+12*(fee:ℤ)≤12*(δ:ℤ)+value a' w' k' p' m':=by
 have ad (x y:ℕ):Nat.add x y=x+y:=rfl
 have mu (x y:ℕ):Nat.mul x y=x*y:=rfl
 simp only[paySide,Bool.and_eq_true,Nat.ble_eq,ad,mu] at h
 have h₁:=evalSide_value (a:=a) (k:=k) h.1.1 m
 have h₂:=evalSide_value (a:=a') (k:=k') h.1.2 m'
 omega
def approvedN(a w k p b r m δ j:ℕ):Bool:=
 allowed a w k p m && allowed (a-b) (w-6) (k-2) (p-r) (m-j) &&
  decide (b≤a∧j≤m∧2≤k∧3≤p∧2*(p+1)≤w∧(r=2∨r=3)) &&
  paySide a w k p m (a-b) (w-6) (k-2) (p-r) (m-j) (penalty a w k m b j+budgetTail a w p m b r j) δ
theorem approvedN_sound(h:approvedN a w k p b r m δ j=true):
  approved a w k p b r m δ j=true:=by
 simp only[approvedN,Bool.and_eq_true,decide_eq_true_eq] at h
 simp only[approved,Bool.and_eq_true,decide_eq_true_eq]
 exact⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2.1,h.1.2.2.2.2.1,
  h.1.2.2.2.2.2.1,h.1.2.2.2.2.2.2,paySide_sound h.2⟩
def pairApprovedN(a w k p b u t r m δ j:ℕ):Bool:=
 allowed a w k p m && allowed (a-b) (w-u) (k-t) (p-r) (m-j) &&
  decide (b≤a∧j≤m∧w-u-3*(k-t+1)≤w-3*(k+1)∧3≤p∧2*(p+1)+1≤w ∧
   (u=6∨u=7∧w%2=1)∧(r=2∨r=3)) &&
  paySide a w k p m (a-b) (w-u) (k-t) (p-r) (m-j) (pairFee a w k m b u t j+budgetPair a w p m b u r j) δ
theorem pairApprovedN_sound(h:pairApprovedN a w k p b u t r m δ j=true):
  pairApproved a w k p b u t r m δ j=true:=by
 simp only[pairApprovedN,Bool.and_eq_true,decide_eq_true_eq] at h
 simp only[pairApproved,Bool.and_eq_true,decide_eq_true_eq]
 obtain⟨⟨ha,hb,hj,hk,hp,hw,hu,hr⟩,hf⟩:=h
 exact⟨ha,hb,hj,hk,hp,hw,hu,hr,paySide_sound hf⟩
theorem backSide{a' w' k' p' m' fee:ℕ}
  (hp:2*p≤w) (hp':2*p'≤w')
  (h:value a w k p m+12*(fee:ℤ)≤12*(δ:ℤ)+value a' w' k' p' m'):
  paySide a w k p m a' w' k' p' m' fee δ=true:=by
 have ad (x y:ℕ):Nat.add x y=x+y:=rfl
 have mu (x y:ℕ):Nat.mul x y=x*y:=rfl
 simp only[paySide,Bool.and_eq_true,Nat.ble_eq,ad,mu]
 have h₁:=evalSide_value (a:=a) (k:=k) hp m
 have h₂:=evalSide_value (a:=a') (k:=k') hp' m'
 omega
theorem approvedN_eq (a w k p b r m δ j:ℕ) :
   approvedN a w k p b r m δ j=approved a w k p b r m δ j:=by
 apply Bool.eq_iff_iff.mpr
 refine ⟨approvedN_sound, ?_⟩
 simp only[approvedN,approved,Bool.and_eq_true,decide_eq_true_eq]
 rintro ⟨⟨h,h'⟩,hb,hj,hk,hp,hw,hr,hfee⟩
 exact ⟨⟨⟨h,h'⟩,hb,hj,hk,hp,hw,hr⟩,backSide (allowed_scope h).cut (allowed_scope h').cut hfee⟩
theorem pairApprovedN_eq (a w k p b u t r m δ j:ℕ) :
   pairApprovedN a w k p b u t r m δ j=pairApproved a w k p b u t r m δ j:=by
 apply Bool.eq_iff_iff.mpr
 refine ⟨pairApprovedN_sound, ?_⟩
 simp only[pairApprovedN,pairApproved,Bool.and_eq_true,decide_eq_true_eq]
 rintro ⟨⟨h,h'⟩,hb,hj,hk,hp,hw,hu,hr,hfee⟩
 exact ⟨⟨⟨h,h'⟩,hb,hj,hk,hp,hw,hu,hr⟩,backSide (allowed_scope h).cut (allowed_scope h').cut hfee⟩
end Aster71.Hinge
end
noncomputable section
namespace Aster71.Bevel.Rapid
open Finset
/-- A weighted prefix, extended by zero after the argument reaches zero. -/
def area (u:ℕ→ℕ) (v x:ℕ) (f:ℕ→ℕ):ℕ :=
  ∑ j∈range x,f j*u (x-v*j)
def one (_j:ℕ):ℕ:=1
def plus (j:ℕ):ℕ:=j+1
def plain (j:ℕ):ℕ:=j
theorem pad {u:ℕ→ℕ} {v x n:ℕ} (hu:u 0=0) (f:ℕ→ℕ)
    (hv:0<v) (hn:x≤v*n) :
    (∑ j∈range n,f j*u (x-v*j))=area u v x f:=by
  have aux (m:ℕ) (h:x≤v*m) :
      (∑ j∈range m,f j*u (x-v*j)) =
      ∑ j∈range (max n x),f j*u (x-v*j):=by
    have hp (j:ℕ) (hj:m≤j):f j*u (x-v*j)=0:=by
      rw [Nat.sub_eq_zero_of_le (h.trans (Nat.mul_le_mul_left v hj)),hu,mul_zero]
    by_cases hm:m≤ max n x
    · refine sum_subset (range_mono hm) ?_
      intro j _ h
      exact hp j (Nat.le_of_not_lt (by simpa using h))
    · symm
      refine sum_subset (range_mono (le_of_not_ge hm)) ?_
      intro j _ h
      have hj:x≤j:=by simp at h; omega
      rw [Nat.sub_eq_zero_of_le (hj.trans (Nat.le_mul_of_pos_left j hv)),hu,mul_zero]
  exact (aux n hn).trans (aux x (Nat.le_mul_of_pos_left x hv)).symm
theorem shift {u:ℕ→ℕ} {v:ℕ} (hu:u 0=0) (hv:0<v)
    (x l:ℕ) (f:ℕ→ℕ) :
    area u v (x+v*l) f =
    (∑ j∈range l,f j*u (x+v*l-v*j))+area u v x (fun j => f (l+j)):=by
  have h:x+v*l≤v*(l+x):=by
    rw [mul_add]
    have:=Nat.le_mul_of_pos_left x hv
    omega
  rw [← pad hu f hv h,sum_range_add]
  congr 1
  refine sum_congr rfl ?_
  intro j _
  rw [mul_add,show x+v*l-(v*l+v*j)=x-v*j by omega]
theorem weight2 (j:ℕ):weightRow (2+j)=weightRow j+(plus j+2):=by
  unfold weightRow plus
  have a:(2+j)/2=j/2+1:=by omega
  have b:(2+j+1)/2=(j+1)/2+1:=by omega
  rw [a,b,add_mul,mul_add (j/2+1),one_mul,mul_one]
  omega
theorem weight4 (j:ℕ):weightRow (4+j)=weightRow j+(2*plus j+6):=by
  rw [show 4+j=2+(2+j) by omega,weight2,weight2]
  unfold plus
  omega
theorem step2one {u:ℕ→ℕ} {v:ℕ} (hu:u 0=0) (hv:0<v)
    (x:ℕ):area u v (x+v*2) one =
    u (x+v*2-v*0)+u (x+v*2-v*1)+(area u v x one):=by
  rw [shift hu hv x 2]
  have hp (j:ℕ):plus (2+j)=plus j+2:=by unfold plus; omega
  have h:weightRow 0=1∧weightRow 1=2∧weightRow 2=4∧weightRow 3=6:=by decide
  simp only [sum_range_succ,sum_range_zero,zero_add,area,weight2,hp,
    h.1,h.2.1,h.2.2.1,h.2.2.2,add_mul,sum_add_distrib,one,one_mul,
    show plus 0=1 from rfl,show plus 1=2 from rfl,show plus 2=3 from rfl,
    show plus 3=4 from rfl,mul_assoc, ← mul_sum]
  <;> ring
theorem step2plus {u:ℕ→ℕ} {v:ℕ} (hu:u 0=0) (hv:0<v)
    (x:ℕ):area u v (x+v*2) plus =
    u (x+v*2-v*0)+2*u (x+v*2-v*1)+(area u v x plus+2*area u v x one):=by
  rw [shift hu hv x 2]
  have hp (j:ℕ):plus (2+j)=plus j+2:=by unfold plus; omega
  have h:weightRow 0=1∧weightRow 1=2∧weightRow 2=4∧weightRow 3=6:=by decide
  simp only [sum_range_succ,sum_range_zero,zero_add,area,weight2,hp,
    h.1,h.2.1,h.2.2.1,h.2.2.2,add_mul,sum_add_distrib,one,one_mul,
    show plus 0=1 from rfl,show plus 1=2 from rfl,show plus 2=3 from rfl,
    show plus 3=4 from rfl,mul_assoc, ← mul_sum]
  <;> ring
theorem step2weightRow {u:ℕ→ℕ} {v:ℕ} (hu:u 0=0) (hv:0<v)
    (x:ℕ):area u v (x+v*2) weightRow =
    u (x+v*2-v*0)+2*u (x+v*2-v*1)+(area u v x weightRow+1*area u v x plus+2*area u v x one):=by
  rw [shift hu hv x 2]
  have hp (j:ℕ):plus (2+j)=plus j+2:=by unfold plus; omega
  have h:weightRow 0=1∧weightRow 1=2∧weightRow 2=4∧weightRow 3=6:=by decide
  simp only [sum_range_succ,sum_range_zero,zero_add,area,weight2,hp,
    h.1,h.2.1,h.2.2.1,h.2.2.2,add_mul,sum_add_distrib,one,one_mul,
    show plus 0=1 from rfl,show plus 1=2 from rfl,show plus 2=3 from rfl,
    show plus 3=4 from rfl,mul_assoc, ← mul_sum]
  <;> ring
theorem step4one {u:ℕ→ℕ} {v:ℕ} (hu:u 0=0) (hv:0<v)
    (x:ℕ):area u v (x+v*4) one =
    u (x+v*4-v*0)+u (x+v*4-v*1)+u (x+v*4-v*2)+u (x+v*4-v*3)+(area u v x one):=by
  rw [shift hu hv x 4]
  have hp (j:ℕ):plus (4+j)=plus j+4:=by unfold plus; omega
  have h:weightRow 0=1∧weightRow 1=2∧weightRow 2=4∧weightRow 3=6:=by decide
  simp only [sum_range_succ,sum_range_zero,zero_add,area,weight4,hp,
    h.1,h.2.1,h.2.2.1,h.2.2.2,add_mul,sum_add_distrib,one,one_mul,
    show plus 0=1 from rfl,show plus 1=2 from rfl,show plus 2=3 from rfl,
    show plus 3=4 from rfl,mul_assoc, ← mul_sum]
  <;> ring
theorem step4plus {u:ℕ→ℕ} {v:ℕ} (hu:u 0=0) (hv:0<v)
    (x:ℕ):area u v (x+v*4) plus =
    u (x+v*4-v*0)+2*u (x+v*4-v*1)+3*u (x+v*4-v*2)+4*u (x+v*4-v*3)+(area u v x plus+4*area u v x one):=by
  rw [shift hu hv x 4]
  have hp (j:ℕ):plus (4+j)=plus j+4:=by unfold plus; omega
  have h:weightRow 0=1∧weightRow 1=2∧weightRow 2=4∧weightRow 3=6:=by decide
  simp only [sum_range_succ,sum_range_zero,zero_add,area,weight4,hp,
    h.1,h.2.1,h.2.2.1,h.2.2.2,add_mul,sum_add_distrib,one,one_mul,
    show plus 0=1 from rfl,show plus 1=2 from rfl,show plus 2=3 from rfl,
    show plus 3=4 from rfl,mul_assoc, ← mul_sum]
  <;> ring
theorem step4weightRow {u:ℕ→ℕ} {v:ℕ} (hu:u 0=0) (hv:0<v)
    (x:ℕ):area u v (x+v*4) weightRow =
    u (x+v*4-v*0)+2*u (x+v*4-v*1)+4*u (x+v*4-v*2)+6*u (x+v*4-v*3)+(area u v x weightRow+2*area u v x plus+6*area u v x one):=by
  rw [shift hu hv x 4]
  have hp (j:ℕ):plus (4+j)=plus j+4:=by unfold plus; omega
  have h:weightRow 0=1∧weightRow 1=2∧weightRow 2=4∧weightRow 3=6:=by decide
  simp only [sum_range_succ,sum_range_zero,zero_add,area,weight4,hp,
    h.1,h.2.1,h.2.2.1,h.2.2.2,add_mul,sum_add_distrib,one,one_mul,
    show plus 0=1 from rfl,show plus 1=2 from rfl,show plus 2=3 from rfl,
    show plus 3=4 from rfl,mul_assoc, ← mul_sum]
  <;> ring
theorem shape (q r:ℕ) (hr:r<4):pen (4*q+r)=(q+1)*(2*q+r):=by
  unfold pen
  rw [show (4*q+r)/4=q by omega,show 4*q+r-2*q=2*q+r by omega]
theorem nl3V (n:ℕ) :
    120*area pen 1 (4*n+0) one=(((((320*n)+600)*n)+280)*n) ∧
    120*area pen 1 (4*n+0) plus=(((((((320*n)+960)*n)+880)*n)+240)*n) ∧
    120*area pen 1 (4*n+0) weightRow=(((((((((128*n)+640)*n)+1120)*n)+800)*n)+192)*n):=by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩:=ih
    rw [show 4*(n+1)+0=4*n+0+1*4 by omega,
      step4one (show pen 0=0 from rfl) (by decide:0<1) (4*n+0),
      step4plus (show pen 0=0 from rfl) (by decide:0<1) (4*n+0),
      step4weightRow (show pen 0=0 from rfl) (by decide:0<1) (4*n+0)]
    rw [show 4*n+0+1*4-1*0=4*(n+1)+0 by omega,shape (n+1) 0 Dp]
    rw [show 4*n+0+1*4-1*1=4*(n+0)+3 by omega,shape (n+0) 3 Dp]
    rw [show 4*n+0+1*4-1*2=4*(n+0)+2 by omega,shape (n+0) 2 Dp]
    rw [show 4*n+0+1*4-1*3=4*(n+0)+1 by omega,shape (n+0) 1 Dp]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h₁
    · linear_combination h₂+4*h₁
    · linear_combination h₃+2*h₂+6*h₁
theorem nl3W (n:ℕ) :
    120*area pen 1 (4*n+1) one=((((((320*n)+840)*n)+640)*n)+120) ∧
    120*area pen 1 (4*n+1) plus=((((((((320*n)+1280)*n)+1720)*n)+880)*n)+120) ∧
    120*area pen 1 (4*n+1) weightRow=((((((((((128*n)+800)*n)+1840)*n)+1900)*n)+852)*n)+120):=by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩:=ih
    rw [show 4*(n+1)+1=4*n+1+1*4 by omega,
      step4one (show pen 0=0 from rfl) (by decide:0<1) (4*n+1),
      step4plus (show pen 0=0 from rfl) (by decide:0<1) (4*n+1),
      step4weightRow (show pen 0=0 from rfl) (by decide:0<1) (4*n+1)]
    rw [show 4*n+1+1*4-1*0=4*(n+1)+1 by omega,shape (n+1) 1 Dp]
    rw [show 4*n+1+1*4-1*1=4*(n+1)+0 by omega,shape (n+1) 0 Dp]
    rw [show 4*n+1+1*4-1*2=4*(n+0)+3 by omega,shape (n+0) 3 Dp]
    rw [show 4*n+1+1*4-1*3=4*(n+0)+2 by omega,shape (n+0) 2 Dp]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h₁
    · linear_combination h₂+4*h₁
    · linear_combination h₃+2*h₂+6*h₁
theorem nl3X (n:ℕ) :
    120*area pen 1 (4*n+2) one=((((((320*n)+1080)*n)+1120)*n)+360) ∧
    120*area pen 1 (4*n+2) plus=((((((((320*n)+1600)*n)+2800)*n)+2000)*n)+480) ∧
    120*area pen 1 (4*n+2) weightRow=((((((((((128*n)+960)*n)+2720)*n)+3600)*n)+2192)*n)+480):=by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩:=ih
    rw [show 4*(n+1)+2=4*n+2+1*4 by omega,
      step4one (show pen 0=0 from rfl) (by decide:0<1) (4*n+2),
      step4plus (show pen 0=0 from rfl) (by decide:0<1) (4*n+2),
      step4weightRow (show pen 0=0 from rfl) (by decide:0<1) (4*n+2)]
    rw [show 4*n+2+1*4-1*0=4*(n+1)+2 by omega,shape (n+1) 2 Dp]
    rw [show 4*n+2+1*4-1*1=4*(n+1)+1 by omega,shape (n+1) 1 Dp]
    rw [show 4*n+2+1*4-1*2=4*(n+1)+0 by omega,shape (n+1) 0 Dp]
    rw [show 4*n+2+1*4-1*3=4*(n+0)+3 by omega,shape (n+0) 3 Dp]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h₁
    · linear_combination h₂+4*h₁
    · linear_combination h₃+2*h₂+6*h₁
theorem nl3Y (n:ℕ) :
    120*area pen 1 (4*n+3) one=((((((320*n)+1320)*n)+1720)*n)+720) ∧
    120*area pen 1 (4*n+3) plus=((((((((320*n)+1920)*n)+4120)*n)+3720)*n)+1200) ∧
    120*area pen 1 (4*n+3) weightRow=((((((((((128*n)+1120)*n)+3760)*n)+6020)*n)+4572)*n)+1320):=by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩:=ih
    rw [show 4*(n+1)+3=4*n+3+1*4 by omega,
      step4one (show pen 0=0 from rfl) (by decide:0<1) (4*n+3),
      step4plus (show pen 0=0 from rfl) (by decide:0<1) (4*n+3),
      step4weightRow (show pen 0=0 from rfl) (by decide:0<1) (4*n+3)]
    rw [show 4*n+3+1*4-1*0=4*(n+1)+3 by omega,shape (n+1) 3 Dp]
    rw [show 4*n+3+1*4-1*1=4*(n+1)+2 by omega,shape (n+1) 2 Dp]
    rw [show 4*n+3+1*4-1*2=4*(n+1)+1 by omega,shape (n+1) 1 Dp]
    rw [show 4*n+3+1*4-1*3=4*(n+1)+0 by omega,shape (n+1) 0 Dp]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h₁
    · linear_combination h₂+4*h₁
    · linear_combination h₃+2*h₂+6*h₁
def red (x:ℕ):ℕ :=
  let n:=Nat.div x 4
  match Nat.mod x 4 with
  | 0 => (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 128 n) 640) n) 1120) n) 800) n) 192) n)
  | 1 => (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 128 n) 800) n) 1840) n) 1900) n) 852) n) 120)
  | 2 => (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 128 n) 960) n) 2720) n) 3600) n) 2192) n) 480)
  | 3 => (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 128 n) 1120) n) 3760) n) 6020) n) 4572) n) 1320)
  | _ => 0
theorem red_eq (x:ℕ) :
    red x=120*area pen 1 x weightRow:=by
  let n:=Nat.div x 4
  have decomp:x=4*n+Nat.mod x 4:=by
    change x=4*(x/4)+x%4
    omega
  unfold red
  dsimp only
  have fin:Nat.mod x 4<4:=Nat.mod_lt x Dp
  generalize Nat.mod x 4=r at *
  interval_cases r
  · exact ((nl3V n).2.2.symm).trans (congrArg (fun t => 120*area pen 1 t weightRow) decomp.symm)
  · exact ((nl3W n).2.2.symm).trans (congrArg (fun t => 120*area pen 1 t weightRow) decomp.symm)
  · exact ((nl3X n).2.2.symm).trans (congrArg (fun t => 120*area pen 1 t weightRow) decomp.symm)
  · exact ((nl3Y n).2.2.symm).trans (congrArg (fun t => 120*area pen 1 t weightRow) decomp.symm)
theorem nl3Z (n:ℕ) :
    120*area pen 2 (4*n+0) one=(((((160*n)+360)*n)+200)*n) ∧
    120*area pen 2 (4*n+0) plus=(((((((80*n)+320)*n)+400)*n)+160)*n) ∧
    120*area pen 2 (4*n+0) weightRow=(((((((((16*n)+120)*n)+320)*n)+360)*n)+144)*n):=by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩:=ih
    rw [show 4*(n+1)+0=4*n+0+2*2 by omega,
      step2one (show pen 0=0 from rfl) (by decide:0<2) (4*n+0),
      step2plus (show pen 0=0 from rfl) (by decide:0<2) (4*n+0),
      step2weightRow (show pen 0=0 from rfl) (by decide:0<2) (4*n+0)]
    rw [show 4*n+0+2*2-2*0=4*(n+1)+0 by omega,shape (n+1) 0 Dp]
    rw [show 4*n+0+2*2-2*1=4*(n+0)+2 by omega,shape (n+0) 2 Dp]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h₁
    · linear_combination h₂+2*h₁
    · linear_combination h₃+1*h₂+2*h₁
theorem nl30 (n:ℕ) :
    120*area pen 2 (4*n+1) one=((((((160*n)+480)*n)+440)*n)+120) ∧
    120*area pen 2 (4*n+1) plus=((((((((80*n)+400)*n)+700)*n)+500)*n)+120) ∧
    120*area pen 2 (4*n+1) weightRow=((((((((((16*n)+140)*n)+460)*n)+700)*n)+484)*n)+120):=by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩:=ih
    rw [show 4*(n+1)+1=4*n+1+2*2 by omega,
      step2one (show pen 0=0 from rfl) (by decide:0<2) (4*n+1),
      step2plus (show pen 0=0 from rfl) (by decide:0<2) (4*n+1),
      step2weightRow (show pen 0=0 from rfl) (by decide:0<2) (4*n+1)]
    rw [show 4*n+1+2*2-2*0=4*(n+1)+1 by omega,shape (n+1) 1 Dp]
    rw [show 4*n+1+2*2-2*1=4*(n+0)+3 by omega,shape (n+0) 3 Dp]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h₁
    · linear_combination h₂+2*h₁
    · linear_combination h₃+1*h₂+2*h₁
theorem nl31 (n:ℕ) :
    120*area pen 2 (4*n+2) one=((((((160*n)+600)*n)+680)*n)+240) ∧
    120*area pen 2 (4*n+2) plus=((((((((80*n)+480)*n)+1000)*n)+840)*n)+240) ∧
    120*area pen 2 (4*n+2) weightRow=((((((((((16*n)+160)*n)+600)*n)+1040)*n)+824)*n)+240):=by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩:=ih
    rw [show 4*(n+1)+2=4*n+2+2*2 by omega,
      step2one (show pen 0=0 from rfl) (by decide:0<2) (4*n+2),
      step2plus (show pen 0=0 from rfl) (by decide:0<2) (4*n+2),
      step2weightRow (show pen 0=0 from rfl) (by decide:0<2) (4*n+2)]
    rw [show 4*n+2+2*2-2*0=4*(n+1)+2 by omega,shape (n+1) 2 Dp]
    rw [show 4*n+2+2*2-2*1=4*(n+1)+0 by omega,shape (n+1) 0 Dp]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h₁
    · linear_combination h₂+2*h₁
    · linear_combination h₃+1*h₂+2*h₁
theorem nl32 (n:ℕ) :
    120*area pen 2 (4*n+3) one=((((((160*n)+720)*n)+1040)*n)+480) ∧
    120*area pen 2 (4*n+3) plus=((((((((80*n)+560)*n)+1420)*n)+1540)*n)+600) ∧
    120*area pen 2 (4*n+3) weightRow=((((((((((16*n)+180)*n)+780)*n)+1620)*n)+1604)*n)+600):=by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩:=ih
    rw [show 4*(n+1)+3=4*n+3+2*2 by omega,
      step2one (show pen 0=0 from rfl) (by decide:0<2) (4*n+3),
      step2plus (show pen 0=0 from rfl) (by decide:0<2) (4*n+3),
      step2weightRow (show pen 0=0 from rfl) (by decide:0<2) (4*n+3)]
    rw [show 4*n+3+2*2-2*0=4*(n+1)+3 by omega,shape (n+1) 3 Dp]
    rw [show 4*n+3+2*2-2*1=4*(n+1)+1 by omega,shape (n+1) 1 Dp]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h₁
    · linear_combination h₂+2*h₁
    · linear_combination h₃+1*h₂+2*h₁
def blue (x:ℕ):ℕ :=
  let n:=Nat.div x 4
  match Nat.mod x 4 with
  | 0 => (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 16 n) 120) n) 320) n) 360) n) 144) n)
  | 1 => (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 16 n) 140) n) 460) n) 700) n) 484) n) 120)
  | 2 => (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 16 n) 160) n) 600) n) 1040) n) 824) n) 240)
  | 3 => (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 16 n) 180) n) 780) n) 1620) n) 1604) n) 600)
  | _ => 0
theorem blue_eq (x:ℕ) :
    blue x=120*area pen 2 x weightRow:=by
  let n:=Nat.div x 4
  have decomp:x=4*n+Nat.mod x 4:=by
    change x=4*(x/4)+x%4
    omega
  unfold blue
  dsimp only
  have fin:Nat.mod x 4<4:=Nat.mod_lt x Dp
  generalize Nat.mod x 4=r at *
  interval_cases r
  · exact ((nl3Z n).2.2.symm).trans (congrArg (fun t => 120*area pen 2 t weightRow) decomp.symm)
  · exact ((nl30 n).2.2.symm).trans (congrArg (fun t => 120*area pen 2 t weightRow) decomp.symm)
  · exact ((nl31 n).2.2.symm).trans (congrArg (fun t => 120*area pen 2 t weightRow) decomp.symm)
  · exact ((nl32 n).2.2.symm).trans (congrArg (fun t => 120*area pen 2 t weightRow) decomp.symm)
theorem nl33 (n:ℕ) :
    120*area plain 1 (2*n+0) one=(((240*n)+120)*n) ∧
    120*area plain 1 (2*n+0) plus=(((((160*n)+240)*n)+80)*n) ∧
    120*area plain 1 (2*n+0) weightRow=(((((((40*n)+160)*n)+200)*n)+80)*n):=by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩:=ih
    rw [show 2*(n+1)+0=2*n+0+1*2 by omega,
      step2one (show plain 0=0 from rfl) (by decide:0<1) (2*n+0),
      step2plus (show plain 0=0 from rfl) (by decide:0<1) (2*n+0),
      step2weightRow (show plain 0=0 from rfl) (by decide:0<1) (2*n+0)]
    rw [show 2*n+0+1*2-1*0=2*n+2 by omega]
    rw [show 2*n+0+1*2-1*1=2*n+1 by omega]
    simp only [plain]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h₁
    · linear_combination h₂+2*h₁
    · linear_combination h₃+1*h₂+2*h₁
theorem nl34 (n:ℕ) :
    120*area plain 1 (2*n+1) one=((((240*n)+360)*n)+120) ∧
    120*area plain 1 (2*n+1) plus=((((((160*n)+480)*n)+440)*n)+120) ∧
    120*area plain 1 (2*n+1) weightRow=((((((((40*n)+240)*n)+500)*n)+420)*n)+120):=by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨h₁,h₂,h₃⟩:=ih
    rw [show 2*(n+1)+1=2*n+1+1*2 by omega,
      step2one (show plain 0=0 from rfl) (by decide:0<1) (2*n+1),
      step2plus (show plain 0=0 from rfl) (by decide:0<1) (2*n+1),
      step2weightRow (show plain 0=0 from rfl) (by decide:0<1) (2*n+1)]
    rw [show 2*n+1+1*2-1*0=2*n+3 by omega]
    rw [show 2*n+1+1*2-1*1=2*n+2 by omega]
    simp only [plain]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h₁
    · linear_combination h₂+2*h₁
    · linear_combination h₃+1*h₂+2*h₁
def drift (x:ℕ):ℕ :=
  let n:=Nat.div x 2
  match Nat.mod x 2 with
  | 0 => (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 40 n) 160) n) 200) n) 80) n)
  | 1 => (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 40 n) 240) n) 500) n) 420) n) 120)
  | _ => 0
theorem drift_eq (x:ℕ) :
    drift x=120*area plain 1 x weightRow:=by
  let n:=Nat.div x 2
  have decomp:x=2*n+Nat.mod x 2:=by
    change x=2*(x/2)+x%2
    omega
  unfold drift
  dsimp only
  have fin:Nat.mod x 2<2:=Nat.mod_lt x Dp
  generalize Nat.mod x 2=r at *
  interval_cases r
  · exact ((nl33 n).2.2.symm).trans (congrArg (fun t => 120*area plain 1 t weightRow) decomp.symm)
  · exact ((nl34 n).2.2.symm).trans (congrArg (fun t => 120*area plain 1 t weightRow) decomp.symm)
theorem pen4 (x:ℕ):pen (x+4)=pen x+(x+4):=by
  let n:=x/4
  have hx:2*n≤x:=by unfold n; omega
  unfold pen
  change ((x+4)/4+1)*_=(n+1)*(x-2*n)+(x+4)
  rw [show (x+4)/4=n+1 by unfold n; omega,show x+4-2*(n+1)=x-2*n+2 by omega]
  generalize h:x-2*n=a
  rw [show x+4=a+2*n+4 by omega]
  ring
def spill (y r:ℕ):ℕ :=
  if r<2 then 0 else weightRow (y+1)+if r=3 then weightRow (y+2) else 0
theorem cap (y r:ℕ) (hr:r<4) :
    spanCharge y 2 (2*y+r)+area pen 1 (y+r) weightRow =
    spanCharge y 1 (y+r)+area pen 2 (2*y+r) weightRow+spill y r:=by
  rw [← pad (show pen 0=0 from rfl) weightRow (by decide:0<1)
        (show y+r≤1*(y+3) by omega),
      ← pad (show pen 0=0 from rfl) weightRow (by decide:0<2)
        (show 2*y+r≤2*(y+3) by omega),sum_range_add,sum_range_add (n:=y)]
  unfold spanCharge
  simp only [sum_range_succ,sum_range_zero,zero_add,add_zero,one_mul,
    show 2*y+r-2*y=r by omega,show y+r-y=r by omega,
    show y+r-(y+1)=r-1 by omega,show y+r-(y+2)=r-2 by omega,
    show 2*y+r-2*(y+1)=r-2 by omega,show 2*y+r-2*(y+2)=0 by omega]
  interval_cases r <;> norm_num [spill,pen] <;> ring
theorem advance (y d:ℕ) :
    spanCharge y 2 (2*y+(d+4))+spanCharge y 1 (y+d) =
    spanCharge y 2 (2*y+d)+spanCharge y 1 (y+(d+4))+area plain 1 y weightRow:=by
  unfold spanCharge area
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro j hj
  have hj':=mem_range.mp hj
  simp only [plain,one_mul, ← mul_add,
    show 2*y+(d+4)-2*j=2*y+d-2*j+4 by omega,
    show y+(d+4)-j=y+d-j+4 by omega,pen4]
  congr 1
  omega
theorem many (y r n:ℕ) (hr:r<4) :
    spanCharge y 2 (2*y+(4*n+r))+area pen 1 (y+r) weightRow =
    spanCharge y 1 (y+(4*n+r))+area pen 2 (2*y+r) weightRow +
      spill y r+n*area plain 1 y weightRow:=by
  induction n with
  | zero => simpa using cap y r hr
  | succ n ih =>
    rw [show 4*(n+1)+r=4*n+r+4 by omega,Nat.succ_mul n (area plain 1 y weightRow)]
    have h:=advance y (4*n+r)
    omega
def pair (y z:ℕ) :=
  let r:=z%4
  (blue (2*y+r)+120*spill y r+z/4*drift y-red (y+r))/120
theorem pair_eq (y z:ℕ) :
    pair y z=spanCharge y 2 (2*y+z)-spanCharge y 1 (y+z):=by
  have h:=many y (z%4) (z/4) (Nat.mod_lt z Dp)
  rw [show 4*(z/4)+z%4=z by omega] at h
  have h':=congrArg (fun d => 120*d) h
  simp only [mul_add] at h'
  rw [mul_left_comm 120 (z/4)] at h'
  dsimp only [pair]
  rw [blue_eq,red_eq,drift_eq]
  refine Eq.trans ?_ (Nat.mul_div_cancel_left (spanCharge y 2 (2*y+z) -
      spanCharge y 1 (y+z)) (by decide:0<120))
  congr 1
  rw [Nat.mul_sub]
  omega
/-- An integer polynomial on each residue class, including the saturated window. -/
def line (a w y m:ℕ) :=
  let x:=Nat.sub (Nat.add m w) (Nat.add a 1)
  if x≤y then
    (blue (Nat.sub (Nat.add (Nat.add m w) y) (Nat.add a 1))-red x)/120
  else pair y (Nat.sub x y)
theorem exact_line (a w y m:ℕ):line a w y m=fastLine a w y m:=by
  rw [fastLine_eq]
  have h:=line_eq a w y m
  change (if m+w-(a+1)≤y then (blue (m+w+y-(a+1))-red (m+w-(a+1)))/120
    else pair y (m+w-(a+1)-y))=_
  split
  next hx =>
    rw [blue_eq,red_eq,
      ← pad (show pen 0=0 from rfl) weightRow (by decide:0<2)
        (show m+w+y-(a+1)≤2*y by omega),
      ← pad (show pen 0=0 from rfl) weightRow (by decide:0<1)
        (show m+w-(a+1)≤1*y by omega)]
    change (120*spanCharge y 2 (m+w+y-(a+1))-120*spanCharge y 1 (m+w-(a+1)))/120=_
    rw [← Nat.mul_sub,Nat.mul_div_cancel_left _ (by decide:0<120)]
    omega
  next hx =>
    rw [pair_eq,show 2*y+(m+w-(a+1)-y)=m+w+y-(a+1) by omega,
      show y+(m+w-(a+1)-y)=m+w-(a+1) by omega]
    omega
end Aster71.Bevel.Rapid
end
noncomputable section
namespace Aster71.Step14.SlabRate
open Aster71.Bevel.Tilt Aster71.Bevel.Tilt.Four
-- Reverse the slab index, writing x = B - j and S = G + B.
-- Below 2*d, the length is x-d+1. Above 2*d it is x/2+1.
-- P sums the first range. E and O sum the two parities in the second.
section
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000
private def P (m S d h:ℤ):ℤ :=
  3*h*(h+1)*(S*(S*(60*d+60)+d*(-90*d-60*m-30)-60*m+60)
    +d*(d*(50*d+30*m+10)+m*(30*m+40)-40)
    +h*(S*(-60*d-60)+d*(50*d+20*m+20)+h*(30*d-2*h+27)+20*m-27)
    +m*(30*m+10)+2)
private def E (m S h:ℤ):ℤ :=
  6*h*(h+1)*(S*(50*S-50*m+60)
    +h*(S*(40*S-40*m-60)+h*(-90*S+72*h+30*m+33)+m*(20*m+40)-53)
    +m*(25*m+5)+8)
private def O (m S h:ℤ):ℤ :=
  6*(h+1)*(h+2)*(S*(30*S-30*m)
    +h*(S*(40*S-40*m-60)+h*(-90*S+72*h+30*m+69)+m*(20*m+40)+19)
    +m*(15*m+15))
private def correction (m S d:ℤ):ℤ :=
  3*d*(d+1)*(d+2)*(20*S^2-30*S*d-20*S*m+30*S+16*d^2+10*d*m-23*d+10*m^2+7)
private def full (m S x:ℕ):ℤ :=
  if x%2=0 then E m S (x/2:ℕ) else O m S (x/2:ℕ)
private def prefixSum (m S d x:ℕ):ℤ :=
  if x≤2*d then P m S d (x-d:ℕ) else full m S x-correction m S d
private def nbi7 (w z p R m:ℕ):ℤ :=
  let B:=w+z-(2*R+2)
  let d:=B-(p+z-(R+1))
  prefixSum m (R+1-z+B) d (B+1)/10
def rates (w z p R:ℕ):Quadratic :=
  ⟨nbi7 w z p R 0,nbi7 w z p R 1,nbi7 w z p R 2⟩
private theorem succP (m S d h:ℤ) :
    P m S d (h+1)=P m S d h+10*slab36 m (S-(d+h)) (d+h) (h+1):=by
  unfold P slab36
  ring
private theorem succE (m S h:ℤ) :
    O m S h=E m S h+10*slab36 m (S-2*h) (2*h) (h+1):=by
  unfold O E slab36
  ring
private theorem succO (m S h:ℤ) :
    E m S (h+1)= O m S h+10*slab36 m (S-(2*h+1)) (2*h+1) (h+1):=by
  unfold O E slab36
  ring
private theorem edge (m S d:ℤ) :
    P m S d d=E m S d-correction m S d:=by
  unfold P E correction
  ring
private theorem full_succ (m S x:ℕ) :
    full m S (x+1)=full m S x+10*slab36 m (S-(x:ℤ)) x (x/2+1:ℕ):=by
  have hx : ∃ k:ℕ,x=2*k∨x=2*k+1:=⟨x/2,by omega⟩
  obtain ⟨k,hk|hk⟩:=hx
  · subst x
    simp only [full,show (2*k+1)%2=1 by omega,show (2*k)%2=0 by omega,
      show (2*k+1)/2=k by omega,show (2*k)/2=k by omega,ite_eq_left,
      ite_eq_right (show ¬ 1=0 by decide)]
    push_cast
    exact succE _ _ _
  · subst x
    simp only [full,show (2*k+1+1)%2=0 by omega,show (2*k+1)%2=1 by omega,
      show (2*k+1+1)/2=k+1 by omega,show (2*k+1)/2=k by omega,ite_eq_left,
      ite_eq_right (show ¬ 1=0 by decide)]
    push_cast
    exact succO _ _ _
private theorem right (m S d x:ℕ) (h:2*d≤x) :
    prefixSum m S d x=full m S x-correction m S d:=by
  rw [prefixSum]
  split
  · have hx:x=2*d:=by omega
    subst x
    rw [full,ite_eq_left (by omega),show 2*d-d=d by omega,show 2*d/2=d by omega]
    exact edge _ _ _
  · rfl
private theorem succSum (m S d x:ℕ) (h:d≤x) :
    prefixSum m S d (x+1)=prefixSum m S d x +
      10*slab36 m (S-(x:ℤ)) x (min (x/2) (x-d)+1:ℕ):=by
  by_cases ht:x<2*d
  · rw [prefixSum,ite_eq_left (by omega),prefixSum,ite_eq_left (by omega),
      min_eq_right (by omega:x-d≤x/2),show x+1-d=x-d+1 by omega]
    have he:(d:ℤ)+(x-d:ℕ)=x:=by omega
    have hp:=succP m S d (x-d:ℕ)
    rw [he] at hp
    rw [Nat.cast_add,Nat.cast_one]
    exact hp
  rw [right m S d (x+1) (by omega),right m S d x (by omega),
    min_eq_left (by omega:x/2≤x-d),full_succ]
  ring
private theorem cumulative (m G B zCap i:ℕ) (hi:i≤min B zCap+1) :
    10*na02 m G B zCap i =
      prefixSum m (G+B) (B-zCap) (B+1)-prefixSum m (G+B) (B-zCap) (B+1-i):=by
  induction i with
  | zero => simp [na02]
  | succ i ih =>
    rw [na02,mul_add,ih (by omega)]
    have hs:=succSum m (G+B) (B-zCap) (B-i) (by omega)
    have e:(↑(G+B):ℤ)-(B-i:ℕ)=↑(G+i):=by omega
    have hmin:min ((B-i)/2) (B-i-(B-zCap))=min ((B-i)/2) (zCap-i):=by omega
    rw [e,hmin] at hs
    rw [show B+1-(i+1)=B-i by omega,show B+1-i=B-i+1 by omega,hs]
    ring
private theorem closed (m G B zCap:ℕ):prefixSum m (G+B) (B-zCap) (B+1) =
    10*na02 m G B zCap (min B zCap+1):=by
  rw [cumulative _ _ _ _ _ le_rfl,show B+1-(min B zCap+1)=B-zCap by omega]
  have:prefixSum m (G+B) (B-zCap) (B-zCap)=0:=by
    rw [prefixSum,ite_eq_left (by omega)]
    simp [P]
  rw [this,sub_zero]
private theorem compact_eq (w z p R m:ℕ):nbi7 w z p R m=nbt7 w z p R m:=by
  rw [nb5g,naV1,nbi7]
  rw [closed]
  omega
theorem rates_eq (w z p R:ℕ):rates w z p R=samples w z p R:=by
  simp only [rates,samples,compact_eq]
end
end Aster71.Step14.SlabRate
namespace Aster71.Biv.Tariff18
def anchored(a w t:ℕ):ℕ:=
 let m:=a+t
 let r:=w/6
 let x:=if 9≤r∧w<3*(m/4) then linearPart (r-9) (w%6) m else amplify 960 (evalMain m w)
 asNat (blend x (invert (amplify 960 (evalTail w (w+t)))))/960
theorem anchored_eq(a w t:ℕ):anchored a w t=costFast a w (a+t):=by
 rw[←fastCost_eq]
 unfold anchored fastCost
 dsimp only
 rw[show w+(a+t)-a=w+t by omega,if_neg (by omega:¬(36≤w+t∧w+t<3*(w/6)))]
end Aster71.Biv.Tariff18
namespace Aster71.Bevel
open Biv Swell
def hotFixedC(a w z:ℕ):=
 let n:=a+2*w
 let v:=w-3*(z+1)
 decide (2*w≤a∧3*(z+1)≤w ∧
  Tariff18.anchored a w (2*w)=n*massFast a w-1*degFast a w ∧
  Tariff18.anchored (a-z-1) v (2*w+z+1)=n*massFast (a-z-1) v-1*degFast (a-z-1) v)
theorem hotFixedC_eq(a w z:ℕ):hotFixedC a w z=hotC a w z:=by
 unfold hotFixedC hotC
 dsimp only
 by_cases ha:2*w≤a
 · by_cases hw:3*(z+1)≤w
   · simp only[Tariff18.anchored_eq,show a-z-1+(2*w+z+1)=a+2*w by omega]
   · simp[hw]
 · simp[ha]
def hotFixed(a w z p m:ℕ):=
 if w≤z then hotTest a w z p m
 else decide (m≤a+2*w∧(w≤2*p+1∨(2*p≤w∧(3*z≤w∧z+2≤p∧2*w≤5*p+4)∧w≤2*p+z))) &&
  hotFixedC a w z
theorem hotFixed_eq:hotFixed=hotTest:=by
 funext a w z p m
 simp only[hotFixed,hotFixedC_eq]
 split_ifs with h
 · rfl
 · rw[hotTest,if_neg h]
end Aster71.Bevel
end
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 28000
noncomputable section
namespace Aster71.Step14.Speed
open Swell Swell.RowPlan Banner
def low(x y:ℕ):ℕ:=Nat.sub x (Nat.sub x y)
def up(x y:ℕ):ℕ:=Nat.add y (Nat.sub x y)
theorem low_eq(x y:ℕ):low x y=min x y:=by
 change x-(x-y)=_
 rw[Nat.min_def]
 split
 · next h=>rw[Nat.sub_eq_zero_of_le h,Nat.sub_zero]
 · next h=>exact Nat.sub_sub_self (Nat.le_of_not_le h)
theorem up_eq(x y:ℕ):up x y=max x y:=by
 change y+(x-y)=_
 rw[Nat.max_def]
 split
 · next h=>rw[Nat.sub_eq_zero_of_le h,Nat.add_zero]
 · next h=>rw[Nat.add_comm,Nat.sub_add_cancel (Nat.le_of_not_le h)]
section
local infixl:65 (priority:=high)"+"=> Nat.add
local infixl:65 (priority:=high)"-"=> Nat.sub
local infixl:70 (priority:=high)"*"=> Nat.mul
local infixl:70 (priority:=high)"/"=> Nat.div
local infixl:70 (priority:=high)"%"=> Nat.mod
private def rule(n a b c d e:ℕ):ℕ:=
 let g:=n*(n-1)
 let h:=g*(n-2)
 let l:=h*(n-3)
 let m:=l*(n-4)
 (120*n*a+60*g*b+20*h*(c+a)+5*l*(d+3*b)+m*(e+6*c+a)) -
  (60*g*a+20*h*(2*b)+5*l*(3*c+a)+m*(4*d+4*b))
private def panel(f:ℕ→ℕ)(n:ℕ):ℕ:=
 bif Nat.blt n 5 then
  match n with
  | 0=>0
  | 1=>120*f 0
  | 2=>120*(f 0+f 1)
  | 3=>120*(f 0+f 1+f 2)
  | _=>120*(f 0+f 1+f 2+f 3)
 else rule n (f 0) (f 1) (f 2) (f 3) (f 4)
private def total(P:RowPlan)(F:ℕ→ℕ)(i j:ℕ)(A B:ℤ)(d:ℕ):=
 let r:=P.stride
 let h:=j-i+r-1
 let v:=A.toNat
 let u:=B.toNat
 let t:=(-A).toNat
 (foldGrid (fun z=>panel (fun k=>
  let e:=i+z+r*k
  F e*(v+u*e-t)) ((h-z)/r)) r)/(720*d)
private def parts(P:RowPlan)(F:ℕ→ℕ)(j:ℕ)(A B:ℤ)(d:ℕ):ℕ→List ℕ→Option ℕ
 | i,[]=>bif Nat.beq i j then some 0 else bif P.valid i j then some (total P F i j A B d) else none
 | i,k::ks=>
  bif Nat.beq i j then some 0 else
  bif P.valid i j then some (total P F i j A B d) else
  bif Nat.blt i k&&Nat.blt k j then
   bif P.valid i k then (parts P F j A B d k ks).map (total P F i k A B d+·) else none
  else parts P F j A B d i ks
private def fixed(P:RowPlan)(F:ℕ→ℕ)(s t x:ℕ):=parts P F t x 0 1 s P.breaks
private def rise(P:RowPlan)(F:ℕ→ℕ)(s t q d i x j y:ℕ):=
 let a:=low t (up s ((i*d+q-1)/q))
 let den:=(j-i)*d
 let b:=y-x
 add (fixed P F s a x) (parts P F t (Int.subNatNat (x*den) (i*d*b)) (↑(q*b:ℕ)) den a P.breaks)
private def walk(P:RowPlan)(F:ℕ→ℕ)(w u q s i x:ℕ):List Node→Option ℕ
 | []=>fixed P F s (w+1) x
 | ⟨j,y⟩::xs=>
  let r:=up s (stop w u q j)
  bif Nat.blt i j then add (rise P F s r q (6*radius u) i x j y) (walk P F w u q r j y xs) else none
def eval(n:Nodes)(P:RowPlan)(F:ℕ→ℕ)(w v q c:ℕ):=
 match walk P F w v q 0 0 n.origin n.rest with
 | some x=>Nat.ble x c
 | none=>false
end
private theorem tiny (f:ℕ→ℕ)(n:ℕ):panel f n=naturalPanel f n:=by
 unfold panel
 simp only[Bool.cond_eq_ite,Nat.blt_eq]
 split
 · interval_cases n <;> norm_num [naturalPanel,naturalRule] <;> omega
 · rfl
private theorem total_eq:total=fun P F i j A B d=>P.cheapLeaf F i j A B d:=by
 funext P F i j A B d
 simp only[total,tiny,cheapLeaf] <;> rfl
private theorem parts_eq:parts=fun P F j A B d i ks=>P.quickSplit F j A B d i ks:=by
 funext P F j A B d i ks
 induction ks generalizing i with
 | nil=>simp only[parts,quickSplit,Bool.cond_eq_ite,Nat.beq_eq,total_eq] <;> rfl
 | cons k ks ih=>
   simp only[parts,quickSplit,Bool.cond_eq_ite,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq,total_eq,ih] <;> rfl
private theorem fixed_eq:fixed=fun P F s t x=>P.quickConst F s t x:=by
 funext P F s t x
 simp only[fixed,quickConst,parts_eq]
private theorem rise_eq:rise=fun P F s t q d i x j y=>P.quickRamp F s t q d i x j y:=by
 funext P F s t q d i x j y
 simp only[rise,quickRamp,low_eq,up_eq,fixed_eq,parts_eq,Int.subNatNat_eq_coe,
   show ∀m n:ℕ,Nat.mul m n=m*n from fun _ _=>rfl,Nat.cast_mul] <;> rfl
private theorem walk_eq:walk=fun P F w u q s i x l=>P.quickList F w u q s i x l:=by
 funext P F w u q s i x l
 induction l generalizing s i x with
 | nil=>simp only[walk,quickList,fixed_eq] <;> rfl
 | cons p l ih=>
   rcases p with ⟨j,y⟩
   simp only[walk,quickList,rise_eq,Bool.cond_eq_ite,Nat.blt_eq,up_eq,ih] <;> rfl
theorem eval_eq(n:Nodes)(P:RowPlan)(F:ℕ→ℕ)(w v q c:ℕ)
 (h:∀t,F t=(P.eval t).toNat):eval n P F w v q c=n.test P w v q c:=by
 have e:F=(fun t=>(P.eval t).toNat):=funext h
 rw[e]
 simp only[eval,Nodes.test,walk_eq] <;> rfl
end Aster71.Step14.Speed
end
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
noncomputable section
namespace Aster71.Step14.Swift18
open Biv Swell Biv.TicketCost18
def ok(a b c d e f k h x P i:ℕ):=
 let s:=Nat.shiftRight P (182*i)
 decide (((((a*x+b)*x+c)*x+d)*x+e)*x+f=k*(s%137438953472) ∧
  ((((5*a*x+4*b)*x+3*c)*x+2*d)*x+e)*h=k*(Nat.shiftRight s 37%68719476736) ∧
  (((10*a*x+6*b)*x+3*c)*x+d)*h*h=k*(Nat.shiftRight s 73%8589934592) ∧
  ((10*a*x+4*b)*x+c)*h*h*h=k*(Nat.shiftRight s 106%1073741824) ∧
  (5*a*x+b)*h*h*h*h=k*(Nat.shiftRight s 136%67108864) ∧
  a*h*h*h*h*h=k*(Nat.shiftRight s 162%1048576))
theorem checked{a b c d e f k h x P i:ℕ}(v:ok a b c d e f k h x P i=true)(q:ℕ)(hk:0<k):
 let n:=x+h*q
 (((((a*n+b)*n+c)*n+d)*n+e)*n+f)/(k*120)=valF P i q:=by
 simp only[ok,decide_eq_true_eq] at v
 obtain⟨v₀,v₁,v₂,v₃,v₄,v₅⟩:=v
 let n:=x+h*q
 have step:((((a*n+b)*n+c)*n+d)*n+e)*n+f=
  ((((a*x+b)*x+c)*x+d)*x+e)*x+f+
  q*(((((5*a*x+4*b)*x+3*c)*x+2*d)*x+e)*h+
  q*((((10*a*x+6*b)*x+3*c)*x+d)*h*h+
  q*(((10*a*x+4*b)*x+c)*h*h*h+
  q*((5*a*x+b)*h*h*h*h+q*(a*h*h*h*h*h))))):=by unfold n;ring
 dsimp only
 rw[step,v₀,v₁,v₂,v₃,v₄,v₅]
 have scale(i a b c d e f:ℕ):
  (k*a+i*(k*b+i*(k*c+i*(k*d+i*(k*e+i*(k*f))))))/(k*120)=
  (a+i*(b+i*(c+i*(d+i*(e+i*f)))))/120:=by
   rw[show k*a+i*(k*b+i*(k*c+i*(k*d+i*(k*e+i*(k*f)))))=
    k*(a+i*(b+i*(c+i*(d+i*(e+i*f))))) by ring,Nat.mul_div_mul_left _ _ hk]
 exact scale _ _ _ _ _ _ _
section
local infixl:65 (priority:=high)"+"=> Nat.add
local infixl:65 (priority:=high)"-"=> Nat.sub
local infixl:70 (priority:=high)"*"=> Nat.mul
local infixl:70 (priority:=high)"/"=> Nat.div
local infixl:70 (priority:=high)"%"=> Nat.mod
def laneQ(s:ℕ):=85778800+150*(s%2)
def pairQ(s:ℕ):=6966143040+48750*(s%2)
def tailQ(s:ℕ):=226252644864+Nat.shiftRight 0x3c72f9000004b0003c774900000900003c75f9000007b0003c6b4900000c00003c78f900000ab0003c6e4900000000003c7bf900000db0003c714900000300003c6ff9000010b0003c744900000600 (32*(s%20))%4294967296
def laneR(s:ℕ):=1119686400-400*(s%3)
def pairR(s:ℕ):=269816833440-385600*(s%3)+675*(s%2)
def tailR(s:ℕ):=26006629556864+Nat.shiftRight 0x4e9d20589f4c00b18ed7a00000000058ef4820b13d540000514da0589e0800b1899f200005100058f1f8a0b13c1000004c1520589cc400b192a3a00003cc0058ecc020b13acc00004ec5a058a1d400b18d6b200002880058ef70a0b1398800004fe12058a09000b1901ba00001440058ea3820b13e9800005291a0589f4c00b18ae3200000000058f33ca0b13d5400004d5920589e0800b18d93a00005100058ee0420b13c1000005009a0589cc400b18eaf200003cc0058f0b4a0b13acc00004ad12058a1d400b1915fa00002880058eb7c20b13988000053d5a058a09000b18c27200001440058ee2ca0b13e980 (32*(s%60))%4294967296
def pairP(s:ℕ):=11476009+15*(1-s%2)
def tailP(s:ℕ):=89040315+(1-s%2)*(645-120*(s%4/2))
def partP(s:ℕ):=(((((1*s+195)*s+15190)*s+590850)*s+pairP s)*s+tailP s)/960
def partQ(s:ℕ):=(((((2*s+1625)*s+528040)*s+laneQ s)*s+pairQ s)*s+tailQ s)/19200
def partR(s:ℕ):=(((((1*s+2410)*s+2323160)*s+laneR s)*s+pairR s)*s+tailR s)/129600
end
def guardP(s P:ℕ):=Tests.check (fun i=>
 let x:=i
 ok 1 195 15190 590850 (pairP x) (tailP x) 8 4 x P i) 4
theorem legP{s P m:ℕ}(v:guardP s P=true)(hs:s<6)(hm:36≤m):
 partP (m-36)=valF P (m%4) (m/4-9):=by
 unfold guardP at v
 let i:=m%4
 let x:=i
 let z:=m-36
 have h:z=x+4*(m/4-9):=by unfold z x i;omega
 have h2:Nat.mod z 2=Nat.mod x 2:=by change z%2=x%2;omega
 have h4:Nat.mod z 4=Nat.mod x 4:=by change z%4=x%4;omega
 change partP z=_
 simp only[partP,pairP,tailP,h2,h4]
 rw[h]
 have aux:=@Tests.checked (m%4) 4 _ v (Nat.mod_lt m (by decide))
 exact checked aux (m/4-9) (by decide)
def guardQ(s P:ℕ):=Tests.check (fun i=>
 let x:=20+2*i-s
 ok 2 1625 528040 (laneQ x) (pairQ x) (tailQ x) 160 20 x P i) 10
theorem legQ{s P m:ℕ}(v:guardQ s P=true)(hs:s<6)(hm:90≤m):
 partQ (2*m-s-160)=valF P (m%10) (m/10-9):=by
 unfold guardQ at v
 let i:=m%10
 let x:=20+2*i-s
 let z:=2*m-s-160
 have h:z=x+20*(m/10-9):=by unfold z x i;omega
 have h2:Nat.mod z 2=Nat.mod x 2:=by change z%2=x%2;omega
 have h20:Nat.mod z 20=Nat.mod x 20:=by change z%20=x%20;omega
 change partQ z=_
 simp only[partQ,laneQ,pairQ,tailQ,h2,h20]
 rw[h]
 have aux:=@Tests.checked (m%10) 10 _ v (Nat.mod_lt m (by decide))
 exact checked aux (m/10-9) (by decide)
def guardR(s P:ℕ):=Tests.check (fun i=>
 let x:=60+3*i-2*s
 ok 1 2410 2323160 (laneR x) (pairR x) (tailR x) 1080 60 x P i) 20
theorem legR{s P m:ℕ}(v:guardR s P=true)(hs:s<6)(hm:180≤m):
 partR (3*m-2*s-480)=valF P (m%20) (m/20-9):=by
 unfold guardR at v
 let i:=m%20
 let x:=60+3*i-2*s
 let z:=3*m-2*s-480
 have h:z=x+60*(m/20-9):=by unfold z x i;omega
 have h2:Nat.mod z 2=Nat.mod x 2:=by change z%2=x%2;omega
 have h3:Nat.mod z 3=Nat.mod x 3:=by change z%3=x%3;omega
 have h60:Nat.mod z 60=Nat.mod x 60:=by change z%60=x%60;omega
 change partR z=_
 simp only[partR,laneR,pairR,tailR,h2,h3,h60]
 rw[h]
 have aux:=@Tests.checked (m%20) 20 _ v (Nat.mod_lt m (by decide))
 exact checked aux (m/20-9) (by decide)
def fast(n s m:ℕ):Note:=
 (Nat.add (partP (Nat.sub m 36))
  (bif Nat.ble (Nat.mul 4 n) m then partR (Nat.sub (Nat.sub (Nat.mul 3 (Nat.sub m (Nat.mul 4 n))) (Nat.mul 2 s)) 480) else 0),
  partQ (Nat.sub (Nat.sub (Nat.mul 2 (Nat.sub m (Nat.mul 3 n))) s) 160))
theorem fast_eq(n s m p q r u v w:ℕ)(hs:s<6)(h:3*n+90≤m)(h₄:m<4*n∨4*n+180≤m)
 (a:guardP s p=true)(b:guardQ s q=true)(c:guardR s r=true):
 fast n s m=tailF n m p q r u v w:=by
 have h3:3*n≤m:=by omega
 have aa:=legP (m:=m) a hs (by omega)
 have bb:=legQ (m:=m-3*n) b hs (by omega)
 have ad(i j:ℕ):Nat.add i j=i+j:=rfl
 have su(i j:ℕ):Nat.sub i j=i-j:=rfl
 have mu(i j:ℕ):Nat.mul i j=i*j:=rfl
 have dv(i j:ℕ):Nat.div i j=i/j:=rfl
 have mo(i j:ℕ):Nat.mod i j=i%j:=rfl
 by_cases t:4*n≤m
 · have cc:=legR (m:=m-4*n) c hs (by omega)
   simp only[fast,tailF,evalV,ad,su,mu,dv,mo,aa,bb,cc,if_pos (show 9*4≤m by omega),if_pos (show 9*10≤m-3*n by omega),if_pos (show 9*20≤m-4*n by omega),Bool.cond_eq_ite,Nat.ble_eq,if_pos h3,if_pos t]
 · simp only[fast,tailF,evalV,ad,su,mu,dv,mo,aa,bb,if_pos (show 9*4≤m by omega),if_pos (show 9*10≤m-3*n by omega),Bool.cond_eq_ite,Nat.ble_eq,if_pos h3,if_neg t]
section
local infixl:65 (priority:=high)"+"=> Nat.add
local infixl:70 (priority:=high)"*"=> Nat.mul
local infixl:70 (priority:=high)"/"=> Nat.div
local infixl:70 (priority:=high)"%"=> Nat.mod
def query(w m:ℕ):Note:=
 let n:=w/6
 bif Nat.ble (3*n+90) m&&Nat.blt m (8*n)&&(Nat.blt m (4*n)||Nat.ble (4*n+180) m)
  then fast n (w%6) m else queryTail w m
end
theorem query_eq:query=queryTail:=by
 funext w m
 simp only[query,Bool.cond_eq_ite,Bool.and_eq_true,Bool.or_eq_true,Nat.blt_eq,Nat.ble_eq,
  show ∀a b:ℕ,Nat.add a b=a+b from fun _ _=>rfl,show ∀a b:ℕ,Nat.mul a b=a*b from fun _ _=>rfl,
  show ∀a b:ℕ,Nat.div a b=a/b from fun _ _=>rfl,show ∀a b:ℕ,Nat.mod a b=a%b from fun _ _=>rfl]
 split
 · next h =>
   unfold queryTail
   dsimp only
   rw[if_pos h.1.2]
   have u:=Nat.mod_lt w (by decide:0<6)
   generalize w%6=s at u ⊢
   interval_cases s <;> apply fast_eq _ _ _ _ _ _ _ _ _ (by decide) h.1.1 h.2 <;> decide +kernel
 · rfl
end Aster71.Step14.Swift18
namespace Aster71.Step14.Speed
open Swell Biv Bevel
def top(w t:ℕ):Bool:=
 let m₀:=momentN 0 w
 let m₁:=momentN 1 w
 let m₂:=momentN 2 w
 let v:=evalTail w (w+t)
 let (x,y,z):=Tariff18.coefficients (w/6-9) (w%6)
 decide (54≤w∧2*w≤t∧m₁≤(w+1)*m₀∧m₂≤w*(w+1)*m₀+m₁∧m₁%2=m₂%2∧
  x=480*m₀∧y+480*m₀=960*m₁∧
  x*t*t+z+960*v.2+960*t*m₁+480*m₁=y*t+960*v.1+960*t*m₀+480*m₂)
private theorem jN(a t x y z r s i j k:ℕ)
 (hj:j≤(a+1)*i)(hk:k≤a*(a+1)*i+j)(he:j%2=k%2)
 (hx:x=480*i)(hy:y+480*i=960*j)
 (hz:x*t*t+z+960*s+960*t*j+480*j=y*t+960*r+960*t*i+480*k):
 (x*(a+t)*(a+t)+z+960*s-(y*(a+t)+960*r))/960 =
 (a+t)*((a+1)*i-j)-1*((a*(a+1)*i+j-k)/2):=by
 let h:=(a+1)*i-j
 let d:=(a*(a+1)*i+j-k)/2
 have hh:h+j=(a+1)*i:=Nat.sub_add_cancel hj
 have hd:2*d+k=a*(a+1)*i+j:=by
  have heven:a*(a+1)%2=0:=by
   rw[Nat.mul_mod]
   rcases Nat.mod_two_eq_zero_or_one a with h|h
   · rw[h,zero_mul];rfl
   · rw[show (a+1)%2=0 by omega,Nat.mul_zero]
  have :a*(a+1)*i%2=0:=by rw[Nat.mul_mod,heven,zero_mul];rfl
  unfold d
  omega
 have key:x*(a+t)*(a+t)+z+960*s+960*d=y*(a+t)+960*r+960*((a+t)*h):=by
  zify at hh hd hx hy hz ⊢
  linear_combination hz+((a:ℤ)*a+2*a*t)*hx-a*hy-960*(a+t)*hh+480*hd
 change _=(a+t)*h-1*d
 omega
theorem top_sound{a w t:ℕ}(ha:w≤a)(hs:top w t=true):
 Tariff18.anchored a w t=(a+t)*massFast a w-1*degFast a w:=by
 unfold top at hs
 unfold Tariff18.anchored Tariff18.linearPart
 dsimp only
 generalize h:Tariff18.coefficients (w/6-9) (w%6)=v at hs ⊢
 obtain ⟨x,y,z⟩:=v
 simp only[decide_eq_true_eq] at hs
 obtain ⟨hw,ht,hj,hk,he,hx,hy,hz⟩:=hs
 rw[if_pos (by omega:9≤w/6∧w<3*((a+t)/4))]
 have hw':=Nat.add_le_add_right ha 1
 exact jN a t x y z _ _ _ _ _ (hj.trans (Nat.mul_le_mul_right _ hw'))
  (hk.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha hw')) _)) he hx hy hz
def testTop(a w t:ℕ):Bool:=
 bif Nat.ble w a&&top w t then true else
  decide (Tariff18.anchored a w t=(a+t)*massFast a w-1*degFast a w)
theorem testTop_eq(a w t:ℕ):
 testTop a w t=decide (Tariff18.anchored a w t=(a+t)*massFast a w-1*degFast a w):=by
 simp only[testTop,Bool.cond_eq_ite,Bool.and_eq_true,Nat.ble_eq]
 split
 · next h=>simp only[top_sound h.1 h.2,decide_true]
 · rfl
def cropTop(a w z:ℕ):=
 Nat.ble (2*w) a&&Nat.ble (3*(z+1)) w &&
  testTop a w (2*w)&&testTop (a-z-1) (w-3*(z+1)) (2*w+z+1)
theorem cropTop_eq:cropTop=hotC:=by
 funext a w z
 apply Bool.eq_iff_iff.mpr
 simp only[cropTop,hotC,testTop_eq,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq,Tariff18.anchored_eq,and_assoc]
 by_cases h:2*w≤a∧3*(z+1)≤w
 · rw[show a-z-1+(2*w+z+1)=a+2*w by omega]
 · tauto
end Aster71.Step14.Speed
namespace Aster71.Step14.Speed
open Bevel Swell Contact Biv Bevel.Tilt.Four
section
local infixl:65 (priority:=high)"+"=>Nat.add
local infixl:65 (priority:=high)"-"=>Nat.sub
local infixl:70 (priority:=high)"*"=>Nat.mul
local infixl:70 (priority:=high)"/"=>Nat.div
local infixl:70 (priority:=high)"%"=>Nat.mod
def mainNote(q r m:ℕ):Note:=
 let v:=Tariff18.coefficients q r
 (v.1*m*m+v.2.2,v.2.1*m)
def tailNote(d:ℕ):Note:=
 let f:=(((d+15)*d+70)*d+90)*d*d
 let t:=d%4
 (f,bif Nat.beq t 0 then 56*d else bif Nat.beq t 2 then 56*d+120 else 71*d+105)
def swift(a w m:ℕ):ℕ:=
 let r:=w/6
 TicketCost18.atom (w+m-a) fun d=>
 let x:=bif Nat.ble 9 r&&Nat.blt w (3*(m/4)) then mainNote (r-9) (w%6) m else amplify 960 (evalMain m w)
 let y:=bif Nat.beq d 0&&Nat.blt 0 r then quiet else
  bif Nat.ble 36 d&&Nat.blt d (3*r) then tailNote d else amplify 960 (Swift18.query w d)
 ((x.1+y.2)-(x.2+y.1))/960
def side(s:Hinge.HingeSide)(m:ℕ):ℕ×ℕ:=
 match s with
 | ⟨a,w,n,aSub,C2,C1,C0,D2,D1,D0⟩=>
  (960*swift a w m+(C2*m+C1)*m+C0,960*swift aSub n m+(D2*m+D1)*m+D0)
def made(a w k p m:ℕ):ℕ×ℕ:=
 match Hinge.makeSide 0 w k p with
 | ⟨_,_,n,_,C2,C1,C0,D2,D1,D0⟩=>
  (960*swift a w m+(C2*m+C1)*m+C0,960*swift (a-(k+1)) n m+(D2*m+D1)*m+D0)
def sides(a w k p m a' w' k' p' m' fee δ:ℕ):Bool:=
 let f:=made a w k p m
 let h:=made a' w' k' p' m'
 Nat.ble (2*p) w&&Nat.ble (2*p') w'&&Nat.ble (f.1+h.2+960*fee) (f.2+h.1+960*δ)
def flatFee(b u a w m j δ:ℕ):=
 Nat.ble w a&&Nat.ble (w-u) (a-b)&&Nat.ble (swift a w m) (δ+swift (a-b) (w-u) (m-j))
def polyR(x:ℕ):=
 (((((x+20)*x+140)*x+400)*x+(384+15*(x%2)))*x+120*((x%4+1)/4))/8
def polyB(x:ℕ):=
 let k:=x%2
 let f:=x%4/2
 let g:=f*(1-k)
 (((((x+30)*x+(320+10*k))*x+(1440+180*k))*x+2304+1085*k+240*g)*x+
  k*(2310-240*f)+1440*g)/64
def polyD(x:ℕ):=((((5*x+40)*x+100)*x+80)*x+15*(x%2))/2
def lineCost(a w y m:ℕ):=
 let x:=m+w-(a+1)
 bif Nat.ble x y then
  (polyB (m+w+y-(a+1))-polyR x)/120
 else
  let z:=x-y
  TicketCost18.atom (z%4) fun r=>
  (polyB (2*y+r)+120*Rapid.spill y r+z/4*polyD y-polyR (y+r))/120
def hotN(a w z p m:ℕ):=
 bif Nat.ble w z then
  let n:=up m (a+2*w)
  Nat.ble w a&&Nat.ble w (2*p+1)&&Nat.ble (swift a w n) (n*massFast a w-degFast a w)
 else
  Nat.ble m (a+2*w)&&(Nat.ble w (2*p+1)||Nat.ble (2*p) w&&Nat.ble (3*z) w &&
    Nat.ble (z+2) p&&Nat.ble (2*w) (5*p+4)&&Nat.ble w (2*p+z))&&cropTop a w z
end
theorem mainNote_eq:mainNote=Tariff18.linearPart:=by
 funext q r m
 unfold mainNote Tariff18.linearPart
 cases Tariff18.coefficients q r
 rfl
theorem tailNote_eq:tailNote=Tariff18.tailPart:=by
 funext d
 simp only [tailNote,Tariff18.tailPart,Bool.cond_eq_ite,Nat.beq_eq] <;> rfl
theorem swift_eq:swift=Tariff18.swift:=by
 funext a w m
 simp only [swift,Tariff18.swift,Swift18.query_eq,mainNote_eq,tailNote_eq,
  show ∀(n:ℕ)(f:ℕ→ℕ),TicketCost18.atom n f=f n from fun _ _=>rfl,
  Bool.cond_eq_ite,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,Nat.blt_eq] <;> rfl
theorem side_eq:side=Hinge.evalSide:=by
 funext s m
 rcases s with ⟨a,w,n,aSub,C2,C1,C0,D2,D1,D0⟩
 simp only [side,Hinge.evalSide,swift_eq] <;> rfl
private theorem jO(a w k p m:ℕ):made a w k p m=side (Hinge.makeSide a w k p) m:=by
 unfold made Hinge.makeSide
 dsimp only
 split <;> rfl
theorem sides_eq:sides=Hinge.paySide:=by
 funext a w k p m a' w' k' p' m' fee δ
 simp only [sides,Hinge.paySide,jO,side_eq] <;> rfl
theorem flatFee_eq:flatFee=Flat.bulkTest:=by
 funext b u a w m j δ
 apply Bool.eq_iff_iff.mpr
 simp only [flatFee,Flat.bulkTest,swift_eq,Tariff18.swift_eq,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq,and_assoc] <;> rfl
theorem polyB_eq:polyB=Rapid.blue:=by
 funext x
 suffices ∀ u t:ℕ,t<4→polyB (4*u+t)=Rapid.blue (4*u+t) by
  simpa only[Nat.div_add_mod] using this (x/4) (x%4) (Nat.mod_lt x (by decide))
 intro u t ht
 have q:(4*u+t)/4=u:=by omega
 have k:(4*u+t)%4=t:=by omega
 have e:(4*u+t)%2=t%2:=by omega
 have ad(i j:ℕ):Nat.add i j=i+j:=rfl
 have su(i j:ℕ):Nat.sub i j=i-j:=rfl
 have mu(i j:ℕ):Nat.mul i j=i*j:=rfl
 have dv(i j:ℕ):Nat.div i j=i/j:=rfl
 have mo(i j:ℕ):Nat.mod i j=i%j:=rfl
 simp only [polyB,Rapid.blue,ad,su,mu,dv,mo,q,k,e]
 apply Nat.div_eq_of_eq_mul_left (by decide:0<64)
 interval_cases t <;> norm_num [ad,su,mu,dv,mo] <;> ring
theorem polyR_eq:polyR=Rapid.red:=by
 funext x
 suffices ∀ u t:ℕ,t<4→polyR (4*u+t)=Rapid.red (4*u+t) by
  simpa only[Nat.div_add_mod] using this (x/4) (x%4) (Nat.mod_lt x (by decide))
 intro u t ht
 have q:(4*u+t)/4=u:=by omega
 have k:(4*u+t)%4=t:=by omega
 have e:(4*u+t)%2=t%2:=by omega
 have ad(i j:ℕ):Nat.add i j=i+j:=rfl
 have su(i j:ℕ):Nat.sub i j=i-j:=rfl
 have mu(i j:ℕ):Nat.mul i j=i*j:=rfl
 have dv(i j:ℕ):Nat.div i j=i/j:=rfl
 have mo(i j:ℕ):Nat.mod i j=i%j:=rfl
 simp only [polyR,Rapid.red,ad,su,mu,dv,mo,q,k,e]
 apply Nat.div_eq_of_eq_mul_left (by decide:0<8)
 interval_cases t <;> norm_num [ad,su,mu,dv,mo] <;> ring
theorem polyD_eq:polyD=Rapid.drift:=by
 funext x
 suffices ∀ u t:ℕ,t<2→polyD (2*u+t)=Rapid.drift (2*u+t) by
  simpa only[Nat.div_add_mod] using this (x/2) (x%2) (Nat.mod_lt x (by decide))
 intro u t ht
 have q:(2*u+t)/2=u:=by omega
 have k:(2*u+t)%2=t:=by omega
 have e:(2*u+t)%2=t%2:=by omega
 have ad(i j:ℕ):Nat.add i j=i+j:=rfl
 have su(i j:ℕ):Nat.sub i j=i-j:=rfl
 have mu(i j:ℕ):Nat.mul i j=i*j:=rfl
 have dv(i j:ℕ):Nat.div i j=i/j:=rfl
 have mo(i j:ℕ):Nat.mod i j=i%j:=rfl
 simp only [polyD,Rapid.drift,ad,su,mu,dv,mo,q,k,e]
 apply Nat.div_eq_of_eq_mul_left (by decide:0<2)
 interval_cases t <;> norm_num [ad,su,mu,dv,mo] <;> ring
theorem lineCost_eq:lineCost=Rapid.line:=by
 funext a w y m
 simp only [lineCost,Rapid.line,Rapid.pair,
 show ∀(n:ℕ)(f:ℕ→ℕ),TicketCost18.atom n f=f n from fun _ _=>rfl,polyB_eq,polyR_eq,polyD_eq,Bool.cond_eq_ite,Nat.ble_eq] <;> rfl
theorem hotN_eq:hotN=hotTest:=by
 funext a w z p m
 simp only [hotN,hotTest,Bool.cond_eq_ite,Nat.ble_eq,cropTop_eq,up_eq,swift_eq,Tariff18.swift_eq]
 split <;> apply Bool.eq_iff_iff.mpr <;>
   simp only [hot,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,decide_eq_true_eq,and_assoc] <;> rfl
end Aster71.Step14.Speed
namespace Aster71.Step14.Speed
open Bevel CoverPack Swell Contact Biv Bevel.Tilt.Four
section
local infixl:65 (priority:=high)"+"=>Nat.add
local infixl:65 (priority:=high)"-"=>Nat.sub
local infixl:70 (priority:=high)"*"=>Nat.mul
local infixl:70 (priority:=high)"/"=>Nat.div
local infixl:70 (priority:=high)"%"=>Nat.mod
def fits(a w z p y m:ℕ):=
 Nat.beq ((2*w-(a))+(2*y-(w))+(y-(2*z))+(y-(p))+(m+y-(a))+(m+w+3*y-(a+4*p))+(m+w+y-(a+2*(z+p)))) 0
def rim(a w z p R m:ℕ):=
 Nat.beq ((m+w-(a+R))+(2*w-(m+R))+(2*z-(R))+(p-(R))+(3*z-(w))+(R+1-(p+z))+(2*R+2-(w+z))) 0
def allow(a w k p m:ℕ):Bool:=
 Nat.beq ((2*w-(a))+(3*w-(2*m))+(m-(a))+(3*(k+1)-(w))+(k+2-(p))+(2*w-(5*p+4))+(2*p-(w))+(w-(2*p+k))) 0
def deltaFee(R r x y:ℕ):=
 bif Nat.beq y 0 then 0 else low (Nat.pow (y+10) 5/1440) ((y+2*(R-r)-x)*Nat.pow (y+10) 4/288)
def eye(w m a k:ℕ):=w+m-a-2*k-4
def offset(a w k m b u t j:ℕ):=
 deltaFee (w-3*(k+1)) (w-u-3*(k-t+1)) (eye w m a k) (eye (w-u) (m-j) (a-b) (k-t))
def twin(n:ℕ):=n*(n+1)/2
def change(a w p m b r j:ℕ):=
 let v:=m+w-(a+p+1)
 Hinge.rows w p*(v*(j+3-b)) +
  (bif Nat.beq r 2 then twin (w-2*(p+1)+1)*twin (v-1) else 0)
def overall(a w p m b u r j:ℕ):=
 bif Nat.beq u 6 then change a w p m b r j else
  change a (w-1) p m b r j+Hinge.spare w p*twin (m+w-(a+p+1)-1)
def bill(a w k p b r m δ j:ℕ):Bool:=
 allow a w k p m&&allow (a-b) (w-6) (k-2) (p-r) (m-j) &&
 Nat.ble b a&&Nat.ble j m&&Nat.ble 2 k&&Nat.ble 3 p&&Nat.ble (2*(p+1)) w &&
 (Nat.beq r 2||Nat.beq r 3) &&
 sides a w k p m (a-b) (w-6) (k-2) (p-r) (m-j) (offset a w k m b 6 2 j+change a w p m b r j) δ
def pairBill(a w k p b u t r m δ j:ℕ):Bool:=
 allow a w k p m&&allow (a-b) (w-u) (k-t) (p-r) (m-j) &&
 Nat.ble b a&&Nat.ble j m&&Nat.ble (w-u-3*(k-t+1)) (w-3*(k+1))&&Nat.ble 3 p &&
 Nat.ble (2*(p+1)+1) w&&(Nat.beq u 6||Nat.beq u 7&&Nat.beq (w%2) 1) &&
 (Nat.beq r 2||Nat.beq r 3) &&
 sides a w k p m (a-b) (w-u) (k-t) (p-r) (m-j)
  (offset a w k m b u t j+overall a w p m b u r j) δ
def work(M j:ℕ):=
 bif Nat.ble 23 M then (Vault.pairOrder M-j)+(Vault.pairOrder M-1-j) else
 bif Nat.beq M 22 then 10-j else bif Nat.beq M 21 then (8-j)+(10-j) else
 bif Nat.beq M 20 then (7-j)+(9-j) else bif Nat.beq M 19 then 10-j else
 bif Nat.beq M 17 then 10-j else bif Nat.beq M 16 then 10-j else
 bif Nat.beq M 15 then 10-j else bif Nat.beq M 18 then 9-j else M-j
def toll(m e j:ℕ):=m-e*j
def localY(b u a w y t:ℕ):=low y ((3*(a-b)+(w-u)-3*t)/5)
end
theorem zeroSum(x y:ℕ):Nat.beq (Nat.add x y) 0=(Nat.beq x 0&&Nat.beq y 0):=by
 apply Bool.eq_iff_iff.mpr
 simp only[Nat.beq_eq,Bool.and_eq_true]
 exact Nat.add_eq_zero_iff
theorem zeroSub(x y:ℕ):Nat.beq (Nat.sub x y) 0=Nat.ble x y:=by
 apply Bool.eq_iff_iff.mpr
 simp only[Nat.beq_eq,Nat.ble_eq]
 exact Nat.sub_eq_zero_iff_le
theorem fits_eq:fits=checksFit:=by
 funext a w z p y m
 apply Bool.eq_iff_iff.mpr
 simp only [fits,checksFit,zeroSum,zeroSub,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq,and_assoc] <;> rfl
theorem rim_eq:rim=rimCheck:=by
 funext a w z p R m
 apply Bool.eq_iff_iff.mpr
 simp only [rim,rimCheck,zeroSum,zeroSub,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq,and_assoc] <;> rfl
theorem allow_eq:allow=Hinge.allowed:=by
 funext a w k p m
 apply Bool.eq_iff_iff.mpr
 simp only [allow,Hinge.allowed,zeroSum,zeroSub,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq,and_assoc] <;> rfl
theorem deltaFee_eq:deltaFee=Trim.changeFee:=by
 funext R r x y
 simp only[deltaFee,Trim.changeFee,Trim.error,Bool.cond_eq_ite,Nat.beq_eq,low_eq] <;> rfl
theorem offset_eq:offset=Hinge.pairFee:=by
 funext a w k m b u t j
 simp only[offset,Hinge.pairFee,deltaFee_eq] <;> rfl
theorem offset6_eq(a w k m b j:ℕ):offset a w k m b 6 2 j=Hinge.penalty a w k m b j:=by
 rw[offset_eq];rfl
theorem change_eq:change=Hinge.budgetTail:=by
 funext a w p m b r j
 simp only[change,Hinge.budgetTail,Bool.cond_eq_ite,Nat.beq_eq] <;> rfl
theorem overall_eq:overall=Hinge.budgetPair:=by
 funext a w p m b u r j
 simp only[overall,Hinge.budgetPair,change_eq,Bool.cond_eq_ite,Nat.beq_eq] <;> rfl
theorem bill_eq:bill=Hinge.approvedN:=by
 funext a w k p b r m δ j
 apply Bool.eq_iff_iff.mpr
 simp only [bill,Hinge.approvedN,sides_eq,offset6_eq,change_eq,allow_eq,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq,decide_eq_true_eq,and_assoc] <;> rfl
theorem pairBill_eq:pairBill=Hinge.pairApprovedN:=by
 funext a w k p b u t r m δ j
 apply Bool.eq_iff_iff.mpr
 simp only [pairBill,Hinge.pairApprovedN,sides_eq,offset_eq,overall_eq,allow_eq,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.beq_eq,decide_eq_true_eq,and_assoc] <;> rfl
theorem work_eq:work=Vault.work:=by
 funext M j
 simp only [work,Vault.work,Bool.cond_eq_ite,Nat.beq_eq,Nat.ble_eq] <;> rfl
theorem toll_eq(m e j:ℕ):toll m e j=payAt m e 0 j:=by
 simp only [toll,payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] <;> rfl
theorem localY_eq:localY=Flat.localTrim:=by
 funext b u a w y t
 simp only[localY,Flat.localTrim,low_eq] <;> rfl
end Aster71.Step14.Speed
namespace Aster71.Swell
open Biv
def ncH9(n a b c d e f:ℕ):ℤ:=
 let t:=n*(n-1)
 let u:=t*(n-2)
 let v:=u*(n-3)
 let w:=v*(n-4)
 let x:=w*(n-5)
 Int.ofNat (720*n*a+360*t*b+120*u*(c+a)+30*v*(d+3*b)+6*w*(e+6*c+a)+x*(f+10*d+5*b)) -
 Int.ofNat (360*t*a+120*u*(2*b)+30*v*(3*c+a)+6*w*(4*d+4*b)+x*(5*e+10*c+a))
theorem nqI0(n a b c d e f:ℕ):
 ncH9 n a b c d e f=newton6 n a b c d e f:=by
 unfold ncH9 newton6 newtonSum
 simp only[Int.ofNat_eq_coe]
 by_cases hn:5≤n
 · push_cast [Nat.cast_sub (show 1≤n by omega),Nat.cast_sub (show 2≤n by omega),
    Nat.cast_sub (show 3≤n by omega),Nat.cast_sub (show 4≤n by omega),Nat.cast_sub hn]
   ring
 · interval_cases n <;> norm_num <;> ring
def nb82(f:ℕ→ℕ)(i j r:ℕ):ℤ:=
 let s:=i+r
 ncH9 (many (j-i) 2 r) (f s) (f (s+2)) (f (s+4)) (f (s+6)) (f (s+8)) (f (s+10))
def na8M(f:ℕ→ℕ)(i j:ℕ):ℤ:=nb82 f i j 0+nb82 f i j 1
theorem ntg0 {f:ℕ→ℕ}{g:ℕ→ℤ}(h:∀i,(f i:ℤ)=g i)(i j:ℕ):
 na8M f i j=fifthPanel g i j:=by
 simp only[na8M,nb82,nqI0,h,fifthPanel,iSum,sample6,zero_add]
end Aster71.Swell
namespace Aster71.Bevel.Tilt.Four
open Finset Aster71.Swell Aster71.Contact Aster71.Biv
variable {a w z p R c d h e:ℕ}
def ncU6 (a w z p:ℕ):ℕ:=
 (w+1)*((z+1)*(p+1)*((a+1)*(1+w+w)+a*(a+1)/2+a*(a+1)*(a+2)/6))+1
theorem ncU7 (hr:Regular a w z p R)(hc:c≤1)(hd:d≤1)(hh:h≤1)(he:e≤1):
 rapidFull a w z p R c d h e<ncU6 a w z p:=by
 rw[rapidFull_eq hr,full,rectangle_eq]
 apply Nat.lt_succ_of_le
 refine le_trans (sum_le_sum (g:=fun _:ℕ=>(z+1)*(p+1)*((a+1)*(1+w+w)+a*(a+1)/2+a*(a+1)*(a+2)/6)) ?_) ?_
 · intro g hg
   have hg':g≤w:=Nat.lt_succ_iff.mp (mem_range.mp hg)
   let x:=min g p
   let y:=min R (w-g)
   have H:multiplicity z x y≤(z+1)*(p+1):=by
    rw[←coefficient]
    refine le_trans (sum_le_sum (g:=fun _:ℕ=>p+1) ?_) ?_
    · intro j _
      unfold last2 x
      omega
    · rw[sum_const,card_range,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by unfold last3;omega)
   unfold valueAt
   refine Nat.mul_le_mul H (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_)
   · exact Nat.mul_le_mul (by omega) (Nat.add_le_add (Nat.add_le_add hc (by nlinarith)) (by nlinarith))
   · simpa only[one_mul] using Nat.mul_le_mul hd (Nat.div_le_div_right (Nat.mul_le_mul (Nat.sub_le a g) (Nat.add_le_add_right (Nat.sub_le a g) 1)) (c:=2))
   · simpa only[one_mul] using Nat.mul_le_mul he (Nat.div_le_div_right (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le a g) (Nat.add_le_add_right (Nat.sub_le a g) 1)) (Nat.add_le_add_right (Nat.sub_le a g) 2)) (c:=6))
 · rw[sum_const,card_range,smul_eq_mul]
theorem nc9H (hr:Regular a w z p R)(c d h e:ℕ):
 rapidFull a w z p R c d h e =
 c*rapidFull a w z p R 1 0 0 0+d*rapidFull a w z p R 0 1 0 0 +
 h*rapidFull a w z p R 0 0 1 0+e*rapidFull a w z p R 0 0 0 1 :=by
 simp only[rapidFull_eq hr,full,rectangle_eq,mul_sum,←sum_add_distrib]
 refine sum_congr rfl ?_
 intro i _
 unfold valueAt
 ring
def nc9G (c d h e B v:ℕ):ℕ:=
 Nat.add (Nat.add (Nat.add (Nat.mul c (Nat.mod v B))
  (Nat.mul d (Nat.mod (Nat.div v B) B))) (Nat.mul h (Nat.mod (Nat.div (Nat.div v B) B) B)))
   (Nat.mul e (Nat.div (Nat.div (Nat.div v B) B) B))
theorem no0h {B x y z t:ℕ} (hx:x<B)(hy:y<B)(hz:z<B) (c d h e:ℕ):
 nc9G c d h e B (x+B*(y+B*(z+B*t)))=c*x+d*y+h*z+e*t:=by
 have hB:0<B:=(Nat.zero_le _).trans_lt hx
 change c*((x+B*(y+B*(z+B*t)))%B)+d*(((x+B*(y+B*(z+B*t)))/B)%B)+
  h*((((x+B*(y+B*(z+B*t)))/B)/B)%B)+e*((((x+B*(y+B*(z+B*t)))/B)/B)/B)=_
 simp only[Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hB,Nat.mod_eq_of_lt hx,
   Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hz,Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,
   Nat.div_eq_of_lt hz,zero_add]
def ncI1(a w z p R c d h e g:ℕ):=12*valueAt a w z p R c d h e g
theorem nqI1(a w z p R c d h e g:ℕ):
 (ncI1 a w z p R c d h e g:ℤ)=token a w z p R c d h e g:=by
 simp only[ncI1,token,Nat.cast_mul,Nat.cast_ofNat]
def ncZ5(a w z p R c d h e:ℕ):=
 let f:=ncI1 a w z p R c d h e
 let I:=p
 let J:=w-R
 (na8M f 0 z+na8M f z I+na8M f I J +
  na8M f J (w+1-p)+na8M f (w+1-p) (w+1)).toNat/8640
theorem nB32:ncZ5=rapidFull:=by
 funext a w z p R c d h e
 simp only[ncZ5,rapidFull,ntg0 (nqI1 _ _ _ _ _ _ _ _ _)]
def ncP5 (a w z p R c d h e:ℕ):ℕ:=
 if w≤a∧R=2*z∧z≤p∧p≤R∧2*R≤w then
  let B:=ncU6 a w z p
  nc9G c d h e B (ncZ5 a w z p R 1 B (B*B) (B*B*B))
 else rapidFull a w z p R c d h e
theorem ns2j :ncP5=rapidFull:=by
 funext a w z p R c d h e
 unfold ncP5
 simp only[nB32]
 split
 · next hr=>
   have hR:Regular a w z p R:=hr
   let B:=ncU6 a w z p
   have hk:rapidFull a w z p R 1 B (B*B) (B*B*B)=
     rapidFull a w z p R 1 0 0 0+B*(rapidFull a w z p R 0 1 0 0+
     B*(rapidFull a w z p R 0 0 1 0+B*rapidFull a w z p R 0 0 0 1)):=by
    rw[nc9H hR 1 B (B*B) (B*B*B)]
    ring
   rw[hk,no0h (ncU7 hR (by decide) (by decide) (by decide) (by decide))
    (ncU7 hR (by decide) (by decide) (by decide) (by decide))
    (ncU7 hR (by decide) (by decide) (by decide) (by decide))]
   exact(nc9H hR ..).symm
 · rfl
def na1V(a w z p R₀ L c d h e:ℕ):=
 ncP5 a w z p R₀ c d h e-fastRows a w (a+w-L) c d h e
theorem nk1Y:na1V=economic:=by
 funext a w z p R₀ L c d h e
 simp only[na1V,economic,ns2j]
def nb94(b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h:ℕ):=
 let n:=limitAt (131071+h) L m e
 decide ((l+1)*(n*na1V (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 1 0 0 0+131071*na1V a w z q₀ J₀ L₀ 0 1 0 0+h*na1V a w z q₀ J₀ L₀ 0 0 1 0+262144*δ+c)
  +h*na1V a w z q₀ J₀ L₀ 0 0 0 1 <
  (l+1)*(n*na1V a w z q₀ J₀ L₀ 1 0 0 0+L*na1V (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 1 0 0 0+131071*na1V (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 1 0 0+
   h*na1V (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 0 1 0)+h*na1V (a-b) (w-u) (z-t₀) (q₀-r₀) (J₀-J₁) (L₀-L₁) 0 0 0 1)
theorem nh0u:nb94=cornerB:=by
 funext b u a w z q₀ J₀ L₀ t₀ r₀ J₁ L₁ l m e δ c L h
 simp only [nb94,cornerB,nk1Y]
end Aster71.Bevel.Tilt.Four
end
noncomputable section
namespace Aster71.Step14.Speed
open Swell Banner SlopeTrim.PairOrder
section
local infixl:65 (priority:=high)"+"=>Nat.add
local infixl:65 (priority:=high)"-"=>Nat.sub
local infixl:70 (priority:=high)"*"=>Nat.mul
def tri(t:ℕ):=t*(t+1)*(t+2)
def pieces(a w y q t:ℕ):ℕ×ℕ:=
 let r:=t-q
 bif Nat.ble q t&&Nat.ble (2*r) w then
  let m:=w-2*r
  let x:=a-r
  let n:=low m r+1
  (n*(6*x*m+9*x+7+3*n*m)+tri (y-2*r-1),n*(n*n+3*n*x+3*m*m)+tri (y-r))
 else (0,0)
def pairRow(a w b y g t:ℕ):=
 let p:=pieces a w y 0 t
 let r:=pieces (a-b) (w-6) (y+g-6) 2 t
 p.1+r.2-(p.2+r.1)
def pairGate(w y q i j:ℕ):=
 Nat.ble j q||Nat.blt w (2*(i-q)) ||
 (Nat.ble q i&&Nat.ble (2*j) (2*q+w+2) &&
  (Nat.ble (3*j) (3*q+w+3)||Nat.ble (w+3*q) (3*i)) &&
  (Nat.ble j (q+y)||Nat.ble (q+y) i)&&(Nat.ble (2*j) (2*q+y+1)||Nat.ble (y+2*q) (2*i+1)))
def pairPlan(a w b y g:ℕ):RowPlan where
 eval:=(SlopeTrim.PairOrder.plan a w b y g).eval
 stride:=1
 valid:=fun i j=>pairGate w y 0 i j&&pairGate (w-6) (y+g-6) 2 i j
 breaks:=(SlopeTrim.PairOrder.plan a w b y g).breaks
end
theorem tri_eq(t:ℕ):(tri t:ℤ)=drop3 t:=by
 change ((t*(t+1)*(t+2):ℕ):ℤ)=_
 unfold drop3
 push_cast
 rfl
theorem pieces_eq(a w y q t:ℕ):((pieces a w y q t).1:ℤ)-(pieces a w y q t).2=SlopeTrim.PairOrder.clear a w y q t:=by
 have ad(m n:ℕ):Nat.add m n=m+n:=rfl
 have su(m n:ℕ):Nat.sub m n=m-n:=rfl
 have mu(m n:ℕ):Nat.mul m n=m*n:=rfl
 simp only[pieces,SlopeTrim.PairOrder.clear,Bool.cond_eq_ite,Bool.and_eq_true,Nat.ble_eq,ad,su,mu,low_eq]
 split
 · simp only[DoubleCut.integrated,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,tri_eq]
   ring
 · simp
theorem pairGate_eq:pairGate=SlopeTrim.PairOrder.bounds:=by
 funext w y q i j
 apply Bool.eq_iff_iff.mpr
 simp only[pairGate,SlopeTrim.PairOrder.bounds,Bool.and_eq_true,Bool.or_eq_true,Nat.ble_eq,Nat.blt_eq,decide_eq_true_eq,and_assoc,or_assoc] <;> rfl
theorem pairPlan_eq:pairPlan=SlopeTrim.PairOrder.plan:=by
 funext a w b y g
 simp only[pairPlan,pairGate_eq] <;> rfl
theorem pairRow_eq(a w b y g t:ℕ):pairRow a w b y g t=((pairPlan a w b y g).eval t).toNat:=by
 have h(x y u v:ℕ): Nat.sub (Nat.add x v) (Nat.add y u)=(((x:ℤ)-y)-((u:ℤ)-v)).toNat:=by
  change x+v-(y+u)=_
  omega
 simp only [pairRow,h,pairPlan,SlopeTrim.PairOrder.plan,pieces_eq] <;> rfl
def paired(s:Sheet)(k:Info)(g:ℕ):=
 let a:=s.a
 let w:=s.w
 let b:=k.b
 let y:=s.cut
 decide (k.r=2∧s.z=w∧s.p=w∧y≤a-w∧2*y≤w ∧
  y+g-6≤a-b-(w-6)∧2*(y+g-6)≤w-6∧6≤y+g) &&
 eval s.fast (pairPlan a w b y g) (pairRow a w b y g) w 6 6 s.c
theorem paired_eq (s:Sheet)(k:Info)(g:ℕ):paired s k g=s.paired k g:=by
 simp only [paired,Sheet.paired,eval_eq _ _ _ _ _ _ _ (pairRow_eq s.a s.w k.b s.cut g)]
 rw[pairPlan_eq]
end Aster71.Step14.Speed
end
end
