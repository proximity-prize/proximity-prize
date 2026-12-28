import ProximityPrize.SubmissionBinaryLower.BinPack25
import ProximityPrize.SubmissionBinaryLower.RatioStep70
import ProximityPrize.SubmissionBinaryLower.FlatCost72
import ProximityPrize.SubmissionBinaryLower.BinPack31
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
section
set_option maxHeartbeats 1200000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ
theorem uCEJ {kind:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D:ℤ}
  (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
  (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (_dbn:0≤db) (tw:(s.finalSource+u)%8≤1)
  (nd:u=0 → 0<n → 0<s.secondNumerator → n-n%2≤D ∧ (D+s.finalSource≤0 ∨ 8∣D+2*s.finalSource))
  (ds:s.secondDenominator+s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
    (2*s.terminalDenominator+s.finalSource)-s.finalSource-1≤D+u) :
  let k:=s.determinantRoot
  let e:=s.finalSource
  let r:=2*s.terminalDenominator+e
  let g:=s.secondNumerator
  let w:=g-s.firstDirection
  let i:=kind.lowAllowance
  404*db+316*dp-632*dt≤157*k+159*r-2*e+69*w-298*g+88*i+157*D:=by
 dsimp only
 have ok:=uCD9 ft tw nd ds
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,_,_,_⟩
 ·simpa using ok
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have ou:=ft.ord
  have zd:=ft.zd
  norm_num at ou zd
  have hd:=ft.lo
  have gg:=raw.noG
  have lo:=raw.low
  clear * - k r w e ou zd hd gg lo
  omega
 clear * - ok;omega
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6200
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ

theorem uCEQ {kind:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D d χ:ℤ}
  (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
  (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (bz:kind=.zero → b=0) (dbn:0≤db)
  (tw:(s.finalSource+u)%8≤1)
  (nd:u=0 → 0<n → 0<s.secondNumerator → n-n%2≤D ∧ (D+s.finalSource≤0 ∨ 8∣D+2*s.finalSource))
  (no:0<s.secondNumerator → kind.lowAllowance≤s.finalSource)
  (mid:Middle69 kind.lowAllowance kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading)
  (strong:∀ c:ℤ, 4*c≤s.leading → 2*c≤s.middle+kind.lowAllowance →
    0<s.secondNumerator → 2*s.terminalDenominator+s.finalSource+kind.lowAllowance<2*s.secondNumerator+3*c →
    s.secondNumerator-s.firstDirection+(2*s.terminalDenominator+s.finalSource)<s.leading+2*s.secondNumerator →
    u=0 ∧ 0<n ∧ (s.leading+2*s.secondNumerator-(s.secondNumerator-s.firstDirection)-
      (2*s.terminalDenominator+s.finalSource)≤n ∨
      2*s.secondNumerator+3*c-(2*s.terminalDenominator+s.finalSource)-kind.lowAllowance≤2*n))
  (pay:let j:=(s.secondNumerator-s.secondDenominator)/32
       2229*(j-j%2+2*(s.secondDenominator/32))-200*((s.finalSource+u)%8)≤d)
  (near:u=0 → 0<n → 0<s.secondNumerator → (n+s.finalSource)%8≤1 ∧
    (let j:=(s.secondNumerator-s.secondDenominator)/32
     let t:=(n+s.finalSource)/8
     2229*(j-j%2+2*(s.secondDenominator/32))+800*(t-t%2)-200*s.finalSource≤d))
  (cuts:ush kind.lowAllowance (2*s.terminalDenominator+s.finalSource) s.finalSource
    (s.secondNumerator-s.firstDirection) s.secondNumerator s.leading s.secondDenominator u D χ)
  (chi0:s.crossPolynomial=0 → 0≤χ) :
  let k:=s.determinantRoot
  let e:=s.finalSource
  let r:=2*s.terminalDenominator+e
  let g:=s.secondNumerator
  let w:=g-s.firstDirection
  let i:=kind.lowAllowance
  let v:=kind.threeCredit
  1676*db+985*dp-24*dt≤522*k+463*r-140*e-169*w-422*g+1219*i-1198*v+322*D+264*χ+d:=by
 dsimp only
 have ki:=ft.st.k
 have si:=ft.st.so
 have rn:=ft.st.rn
 have ii:=ft.st.ii
 have an:=ft.an
 have ha:4*(0:ℤ)≤s.leading:=by clear * - an;omega
 have hk:2*(0:ℤ)≤s.determinantRoot+kind.lowAllowance:=by clear * - ki;omega
 have hw:3*(0:ℤ)≤2*s.determinantRoot-(s.secondNumerator-s.firstDirection)+
     3*kind.lowAllowance-b-4*kind.threeCredit:=by clear * - si;omega
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,B,m,raw⟩
 ·have cb:=pr.middle_lower
  have ne:=strong 0 ha (by clear * - cb;omega)
  have p:=uAu7 ft tw nd no (c:=0) (by clear * - ha;omega) (by decide)
     (by clear * - hk;omega) (by clear * - hw;omega) (by clear * - rn;omega) (.inl rfl) mid ne pay near cuts
  clear * - p
  omega
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have ou:=ft.ord
  have zd:=ft.zd
  have zn:=ft.zn
  norm_num at ou zd
  have hd:=ft.lo
  have gg:=raw.noG
  have lo:=raw.low
  have three:=raw.three
  have bi:=ft.st.bi
  have cx:=raw.cross
  have cf:=pr.umD
  have de:=pr.D_eq
  have chi:=chi0 (by clear * - cx cf de e r;omega)
  have bound:0≤d:=by
   dsimp only at pay
   clear * - ou k r w e zd zn gg pay
   omega
  clear * - ou k r w e zd zn hd gg lo three chi bound
  omega
 have so:=raw.so pr b ft.st.bi bz
 have ca:=raw.a
 have ck:=raw.det
 have cb:=raw.b
 have ch:=raw.pos
 have cr:3*dt≤2*s.terminalDenominator+s.finalSource:=by
  have a:=pr.first_factor
  have b1:=pr.first_source_simple
  have c:=pr.second_factor
  have cp:=pr.cross_polynomial_nonneg
  have q:=pr.D_eq
  have iv:=ft.st.iv
  have vn:=ft.st.vn
  by_contra! bad
  have ni:kind.lowAllowance=1:=by clear * - bad ca cb a b1 c cp q ii iv vn;omega
  have kn:kind.isNode=1:=raw.low.trans ni
  have fy:=pr.originY kn
  have sy:=pr.originY1 kn
  have low:=pr.cross_low
  have zn:=pr.second_denominator_nonneg
  have fd:=pr.first_denominator_nonneg
  clear * - bad ca cb a b1 c cp q ni fy sy low zn fd
  split_ifs at fy sy <;> omega
 have ne:=strong dt (by clear * - ca;omega) (by clear * - cb;omega)
 have p:=uAu7 ft tw nd no (c:=dt) ca (by clear * - ch;omega)
   ck (by clear * - so;omega) cr (.inr raw.three) mid ne pay near cuts
 clear * - p
 omega

end ProximityPrize.SubmissionBinaryLower.T60
end
section
section
set_option maxHeartbeats 2800000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ

/-- Orders of the logarithmic derivative with the middle coefficient restored. -/
structure LogFee72 (i k r e w g a u h : ℤ) : Prop where
 low : -i-((-i-w)%2) ≤ h
 one : g=0 → r=1 → k=0 → w=0 → i=0 → 2≤h
 high : 0<u → r+i<2*g → min (u-1-i) (min (g-(r+i)/2-1-i) (2*r-e-a))≤h

theorem uCTy {i b v k r e w g a z u n D h:ℤ}
 (ft:Frame 5 0 i b v k r e w g a z u n D)
 (mid:Middle69 i v k r e w g a)
 (nd:u=0 → 0<n → n-n%2≤D)
 (fee:LogFee72 i k r e w g a u h) :
 0 ≤ 9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h:=by
 have ii:=ft.st.ii
 have iv:=ft.st.iv
 have vn:=ft.st.vn
 have en:=ft.st.en
 have eu:=ft.st.eu
 have er:=ft.st.er
 have ki:=ft.st.k
 have rn:=ft.st.rn
 have so:4*v-3*i≤2*k-w:=by
   have p:=ft.st.so
   have q:=ft.st.bn
   omega
 have an:=ft.an
 have lo:=ft.lo
 have ff:=fee.low
 have sh:=mid.shift
 have od:=ft.ord
 have gd:=ft.gd
 have ca:=ft.cases
 norm_num at ca od gd
 rcases ca with ⟨gz,wr,_,vr,dd⟩|⟨gp,zz,ve,ca⟩
 ·have sp:=fee.one gz
  clear * - ii vn iv en eu er rn so an lo sh ff sp gz wr vr dd
  by_cases q:v=1
  ·obtain ⟨r2,wn,ww⟩:=vr q
   by_cases ww1:w<0
   ·specialize ww ww1;omega
   omega
  by_cases hh:r=1 ∧ k=0 ∧ w=0 ∧ i=0
  ·have p:=sp hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
   omega
  have vv:v=0:=by omega
  rcases (show i=0 ∨ i=1 by omega) with j|j
  ·by_cases k0:k=0
   ·by_cases w0:w=0 <;> omega
   have kn:0<k:=by omega
   by_cases w0:w≤0 <;> omega
  by_cases k0:k= -1
  ·by_cases w0:w≤0 <;> omega
  omega
 have gg:32≤g:=by omega
 rcases ca with ⟨gr,_,alt,_,_⟩|⟨kr,dg₀,_,uz,nn,alt⟩|⟨w0,w1,w2,_⟩
 ·clear * - ii vn iv en eu so an gg lo sh ff gr alt
  omega
 ·have ge:g%2=0:=by omega
  have dn:=nd uz nn
  have dn0:0≤D:=by omega
  have dg:g-D≤r+i:=by omega
  clear * - ii vn iv en eu er ki so an gg dn dn0 dg sh ff ge ve kr alt
  have wc:w=r-k:=by omega
  by_cases small:r≤5
  ·have rr:r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5:=by omega
   rcases rr with r0|r0|r0|r0|r0|r0 <;> (by_cases v1:v=1 <;> first | omega | (specialize ve v1;omega))
  omega
 ·have up:=fee.high
  have gl:g=32 ∨ 64≤g:=by omega
  clear * - ii vn iv en eu so an gg lo ff up od zz w0 w1 w2 gl
  by_cases pp:0<u ∧ r+i<2*g
  ·specialize up pp.1 pp.2
   rw[min_le_iff,min_le_iff] at up
   rcases up with f|f|f
   ·omega
   ·have h2:2*g-r-3*i-2≤2*h:=by omega
    have d0: -1≤D:=by omega
    have main:r+7*a-4*e-i-22≤2*(9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h):=by omega
    by_cases good:0≤r+7*a-4*e-i-22
    ·omega
    have az:a=0:=by omega
    have gx:g=32:=by omega
    have rx:r=21 ∨ r=22 ∨ r=23 ∨ r=24 ∨ r=25 ∨ r=26:=by omega
    have ux:42≤u → 42≤D+u:=by omega
    rcases rx with r0|r0|r0|r0|r0|r0 <;> rcases (show i=0 ∨ i=1 by omega) with ic|ic <;> omega
   omega
  omega
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 1400000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh ube ubQ

private theorem uCTv {kind:TerminalSiteKind} {s:TerminalPointNumbers}
 (pr:TerminalPointRows kind s)
 (gz:s.secondNumerator=0) (r:2*s.terminalDenominator+s.finalSource=1)
 (k:s.determinantRoot=0) (w:s.secondNumerator-s.firstDirection=0)
 (i:kind.lowAllowance=0) : 2≤s.middle:=by
 have h0:=pr.uiX
 have h1:=pr.first_factor
 have h2:=pr.second_factor
 have h3:=pr.first_source_simple
 have h4:=pr.D_eq
 have h5:=pr.cross_polynomial_nonneg
 have h6:=pr.w_eq
 have h7:=pr.phi_eq
 have h8:=pr.polar_eq
 have h9:=pr.polar_triangle
 have h10:=pr.root_triangle
 have h11:=pr.shift_triangle
 have h12:=pr.first_numerator_nonneg
 clear * - h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 gz r k w i
 omega

theorem uCT3 {kind:TerminalSiteKind} {s:TerminalPointNumbers} {db dp dt b u n D h:ℤ}
  (pr:TerminalPointRows kind s) (mv:ukf db dp dt kind s)
  (ft:Frame 5 0 kind.lowAllowance b kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading s.secondDenominator u n D)
  (mid:Middle69 kind.lowAllowance kind.threeCredit s.determinantRoot
    (2*s.terminalDenominator+s.finalSource) s.finalSource (s.secondNumerator-s.firstDirection)
    s.secondNumerator s.leading)
  (nd:u=0 → 0<n → n-n%2≤D)
  (dbn:0≤db)
  (fee:∀ l:ℤ,l≤s.middle →
    l-(l-(s.secondNumerator-s.firstDirection))%2≤h ∧
    (0<u → 2*s.terminalDenominator+s.finalSource+kind.lowAllowance<2*s.secondNumerator →
     min (min (l+u-1) (l+s.secondNumerator-(2*s.terminalDenominator+s.finalSource+kind.lowAllowance)/2-1))
       (2*(2*s.terminalDenominator+s.finalSource)-s.finalSource-s.leading)≤h)) :
  let k:=s.determinantRoot
  let e:=s.finalSource
  let r:=2*s.terminalDenominator+e
  let g:=s.secondNumerator
  let w:=g-s.firstDirection
  let i:=kind.lowAllowance
  let v:=kind.threeCredit
  27*db+16*dp-32*dt≤9*k+7*r-2*e-2*w-9*g+17*i-22*v+9*D+2*h:=by
 dsimp only
 have ok:=uCTy ft mid nd (h:=h) (by
   have lm:=fee _ pr.middle_lower
   refine ⟨lm.1,?_,?_⟩
   ·intro gz r k w i
    have pp:=(fee 2 (uCTv pr gz r k w i)).1
    rw[w] at pp
    exact pp
   ·intro up rg
    have pp:=lm.2 up rg
    clear * - pp
    omega)
 rcases mv with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,rfl,_,_,_⟩
 ·simpa using ok
 ·obtain ⟨k,r,w,e⟩:=raw.paid pr
  have ou:=ft.ord
  have zd:=ft.zd
  norm_num at ou zd
  have hd:=ft.lo
  have gg:=raw.noG
  have lo:=raw.low
  have three:=raw.three
  have an:=ft.an
  have lm:=raw.middle
  have hh:=(fee _ (le_of_eq lm.symm)).1
  clear * - k r w e ou zd hd gg lo three an lm hh dbn
  omega
 clear * - ok;omega
end ProximityPrize.SubmissionBinaryLower.T60
end
end
section
set_option maxHeartbeats 3500000
set_option maxRecDepth 6400
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh

private theorem u4V {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
 (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3≤j) :
 let h:ℤ:=2^l
 let d:=h*D
 let t:=k-r+w
 0<h ∧ -h≤d ∧ 8*h∣g ∧ h∣d ∧ h∣t ∧
 (t≤ -h ∨ h≤t ∨ t=0) ∧ (d<0 → (t≤ -3*h ∨ 3*h≤t ∨ t=h ∨ t= -h) ∧ 2*h∣t-h) := by
 let h:ℤ:=2^l
 have hp:0<h:=by unfold h;positivity
 have hd:8*h∣(2:ℤ)^j:=by
   change (2:ℤ)^3*2^l ∣ _
   rw [mul_comm,←pow_add];exact pow_dvd_pow _ lj
 have zz:h∣z:=(show h∣8*h from dvd_mul_left _ _).trans (hd.trans ft.zd)
 obtain ⟨v₀,hz⟩:=zz
 have hc:h*(u-v₀)=k-r+w:=by rw[mul_sub,←hz];have ho:=ft.ord;change h*u=_ at ho;omega
 have lo : -h ≤ h*D := by
  have h₁:D≥ -1:=by have:=ft.lo;omega
  simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left h₁ hp.le
 refine ⟨hp,lo,hd.trans ft.gd,dvd_mul_right _ _,⟨u-v₀,hc.symm⟩,?_,?_⟩
 ·rw [←hc]
  rcases lt_trichotomy (u-v₀) 0 with h0|h0|h0
  ·left; simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left (show u-v₀≤ -1 by omega) hp.le
  ·right;right;rw[h0,mul_zero]
  ·right;left;simpa only[mul_one] using mul_le_mul_of_nonneg_left (show 1≤u-v₀ by omega) hp.le
 ·intro neg
  have nd:D<0:=lt_of_not_ge (fun dn=>not_lt.mpr (mul_nonneg hp.le dn) neg)
  have hmod:u%2=1:=by have:=ft.lo;omega
  obtain ⟨b₀,hb⟩:=hd.trans ft.zd
  have ev:v₀=8*b₀:=by apply mul_left_cancel₀ hp.ne';rw [←hz,hb,mul_assoc, mul_left_comm]
  rw [←hc]
  constructor
  ·rcases (show u-v₀≤ -3 ∨ 3≤u-v₀ ∨ u-v₀=1 ∨ u-v₀= -1 by omega) with h0|h0|h0|h0
   ·left;simpa only[mul_comm h (-3)] using mul_le_mul_of_nonneg_left h0 hp.le
   ·right;left;simpa only[mul_comm h 3] using mul_le_mul_of_nonneg_left h0 hp.le
   ·right;right;left;rw[h0,mul_one]
   ·right;right;right;rw[h0,mul_neg_one]
  ·have he:2∣u-v₀-1:=by omega
   rw[mul_comm 2]
   simpa only[mul_sub,mul_one] using mul_dvd_mul_left h he

def uAUr : ueU := ⟨3,10,0,2,-10,14,0,10,0⟩
theorem uCVQ {j l:ℕ} (lj:l+3≤j) (hl:l=6) : uAUr.Good72 1 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l≤g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,uAUr,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def uAA9 : ueU := ⟨13,13,15,-2,-13,28,-50,13,0⟩
theorem uA8S {j l:ℕ} (lj:l+3≤j) (hl:l=2 ∨ l=3) : uAA9.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l≤g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=4 ∨ (2:ℤ)^l=8:=by rcases hl with rfl|rfl <;> decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,uAA9,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 ∨ e=1 := by clear * - en eu; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring (liaSteps := 2400)
 ·omega
def uABA : ueU := ⟨14,14,-15,-3,-13,17,-56,14,0⟩
theorem uA8T {j l:ℕ} (lj:l+3≤j) (hl:l=2 ∨ l=3) : uABA.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l≤g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=4 ∨ (2:ℤ)^l=8:=by rcases hl with rfl|rfl <;> decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,uABA,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 ∨ e=1 := by clear * - en eu; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | (have hw : w≤0 ∨ 1≤w:=(by omega); rcases hw with hw|hw <;> by_cases ht:r≤3 <;> omega)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 ∨ e=1 := by clear * - en eu; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring (liaSteps := 2400)
 ·have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 ∨ e=1 := by clear * - en eu; omega
  have hgg : g=32 ∨ g=64 ∨ g≥96:=(by clear * - gd ge;omega)
  have pp : (2:ℤ)^l=8 → 8∣k-r+w:=by intro h8; rw[←h8];exact tt
  clear * - hb74 he74 hgg an so wm wv wp va ve bn bi er td lo lh upp floor pos pp
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> rcases hgg with gg|gg|gg
  ·by_cases h3:r≤20
   ·omega
   ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r≤42
    ·omega
    ·omega
  ·omega
  ·by_cases h3:r≤21
   ·omega
   ·by_cases h4:k-r+w≤36
    ·omega
    ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r≤41
    ·omega
    ·by_cases h5:k-r+w≤80
     ·omega
     ·omega
  ·omega
  ·omega
  ·omega
  ·omega
  ·by_cases h3:k-r+w≤40
   ·by_cases h4:r≤23
    ·omega
    ·by_cases h5:k-r+w≤36
     ·by_cases h6:r≤25
      ·omega
      ·omega
     ·omega
   ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r≤43
    ·omega
    ·by_cases h5:k-r+w≤80
     ·by_cases h6:r≤45
      ·omega
      ·by_cases h7:k-r+w≤72
       ·omega
       ·omega
     ·omega
  ·omega
  ·by_cases h3:r≤20
   ·omega
   ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r≤42
    ·omega
    ·omega
  ·omega
  ·by_cases h3:k-r+w≤40
   ·by_cases h4:r≤21
    ·omega
    ·by_cases h5:k-r+w≤36
     ·by_cases h6:r≤23
      ·omega
      ·omega
     ·omega
   ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r≤41
    ·omega
    ·by_cases h5:k-r+w≤80
     ·by_cases h6:r≤43
      ·omega
      ·by_cases h7:k-r+w≤72
       ·omega
       ·omega
     ·omega
  ·omega
def uAUs : ueU := ⟨5,5,-6,-1,-5,14,-2,5,0⟩
theorem uCVR {j l:ℕ} (lj:l+3≤j) (hl:l=2) : uAUs.Good72 1 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l≤g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have parity (hn:(2:ℤ)^l*D<0) := (ng hn).2
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,uAUs,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 ∨ e=1 := by clear * - en eu; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring (liaSteps := 2400)
 ·have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 ∨ e=1 := by clear * - en eu; omega
  have hgg : g=32 ∨ g=64 ∨ g≥96:=(by clear * - gd ge;omega)
  have pp:(2:ℤ)^l*D<0 → 8∣k-r+w-4 := by intro hn; specialize parity hn; rw[lh] at parity; exact parity
  clear * - hb74 he74 hgg an so wm wv wp va ve bn bi er td lo lh upp floor pos pp
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> rcases hgg with gg|gg|gg
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:r≤20
    ·omega
    ·by_cases h5:k-r+w≤36
     ·omega
     ·by_cases h6:r≤22
      ·by_cases h7:a≤1
       ·omega
       ·omega
      ·omega
   ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    omega
   ·omega
  ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:r≤21
    ·omega
    ·by_cases h5:k-r+w≤36
     ·by_cases h6:r≤23
      ·omega
      ·by_cases h7:k-r+w≤28
       ·omega
       ·omega
     ·omega
   ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:r≤41
    ·omega
    ·by_cases h5:k-r+w≤84
     ·by_cases h6:r≤43
      ·omega
      ·omega
     ·omega
   ·omega
  ·omega
  ·omega
  ·omega
  ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    omega
   ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    omega
   ·omega
  ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:r≤20
    ·omega
    ·omega
   ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    omega
   ·omega
  ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:k-r+w≤36
    ·by_cases h5:r≤23
     ·omega
     ·omega
    ·omega
   ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    omega
   ·omega
  ·omega
def uAUt : ueU := ⟨3,13,0,3,-13,58,0,13,0⟩
theorem uCVS {j l:ℕ} (lj:l+3≤j) (hl:l=4) : uAUt.Good72 2 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l≤g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=16:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,uAUt,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def uAUu : ueU := ⟨3,13,0,3,-13,13,-14,13,5⟩
theorem uCVT {j l:ℕ} (lj:l+3≤j) (hl:l=6) : uAUu.Good72 4 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l≤g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,uAUu,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 ∨ e=1 := by clear * - en eu; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | grind -ring (liaSteps := 2400)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def uAUv : ueU := ⟨7,7,-7,-1,-7,8,-28,7,0⟩
theorem uCVU {j l:ℕ} (lj:l+3≤j) (hl:4≤l) : uAUv.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l≤g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(16:ℤ)≤2^l:=show (2:ℤ)^4≤2^l from pow_le_pow_right₀ (by decide) hl
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,uAUv,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 ∨ e=1 := by clear * - en eu; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | (have hw : w≤0 ∨ 1≤w:=(by omega); rcases hw with hw|hw <;> by_cases ht:r≤3 <;> omega)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def uAUw : ueU := ⟨7,7,-6,-1,-7,8,-28,7,0⟩
theorem uCVV {j l:ℕ} (lj:l+3≤j) (hl:4≤l) : uAUw.Good72 0 j l := by
 refine ⟨by decide, by decide, by decide, ?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g → 8*(2:ℤ)^l≤g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0) := (ng hn).1
 have lh:(16:ℤ)≤2^l:=show (2:ℤ)^4≤2^l from pow_le_pow_right₀ (by decide) hl
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,uAUw,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false, if_false]
  have hb74:i=0 ∧ v=0 ∨ i=0 ∧ v=1 ∨ i=1 ∧ v=0 := by clear * - ii iv vn; omega
  have he74:e=0 ∨ e=1 := by clear * - en eu; omega
  rcases hb74 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases he74 with rfl|rfl <;> first | omega | (have hw : w≤0 ∨ 1≤w:=(by omega); rcases hw with hw|hw <;> by_cases ht:r≤3 <;> omega)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
end ProximityPrize.SubmissionBinaryLower.T60
end
