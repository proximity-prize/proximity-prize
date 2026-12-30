import ProximityPrize.SubmissionBinaryLower.FourthJet78
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
open Polynomial
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

theorem wedgeBill78 (x c d:F) {A B R:F[X]} (an:A≠0) (bn:B≠0) (rn:R≠0)
 (dp:hasseDeriv 1 (jetP A B R)=0)
 (id:wedge78 c d (jetP A B R)= (jetU A B)^24*hank c d (jetU A B) (R^2))
 (nz:hank c d (jetU A B) (R^2)≠0):
 let k:=2*mult x R-7*mult x B-mult x A
 let m:=mult x (hank c d (jetU A B) (R^2))-8*(mult x A+7*mult x B)
 2*k-12≤m ∧ (k<0 ∨ 0≤m) ∧ (k≠ -2 ∨ -10≤m) ∧ (k< -16 ∨ -32≤m):=by
 let U:=jetU A B
 let p:=jetP A B R
 have un:U≠0:=mul_ne_zero an (pow_ne_zero _ bn)
 have wn:wedge78 c d p≠0:=by rw[id];exact mul_ne_zero (pow_ne_zero _ un) nz
 have vu:mult x U=mult x A+7*mult x B:=by
  rw[show U=A*B^7 from rfl,mult_mul x an (pow_ne_zero _ bn),mult_pow x bn];norm_num
 have vp:mult x p=15*mult x U+2*mult x R:=by
  rw[show p=U^15*R^2 from rfl,mult_mul x (pow_ne_zero _ un) (pow_ne_zero _ rn),mult_pow x un,mult_pow x rn]
  norm_num
 have vw:mult x (wedge78 c d p)=24*mult x U+mult x (hank c d (jetU A B) (R^2)):=by
  rw[id,mult_mul x (pow_ne_zero _ un) nz,mult_pow x un];norm_num
 have nn:=uABH x U
 have nnp:=uABH x p
 dsimp only
 refine ⟨?_,?_,?_,?_⟩
 · have:=wedgeUpper x c d p wn;omega
 · by_cases h:2*mult x R-7*mult x B-mult x A<0
   · exact .inl h
   have:=wedge16 x c d (mult x U).toNat (p:=p) (by omega) wn
   omega
 · by_cases h:2*mult x R-7*mult x B-mult x A= -2
   · rw[hasseDeriv_one] at dp
     have:=wedge14sharp x c d (p:=p) dp (by omega) wn
     omega
   exact .inl h
 · by_cases h:2*mult x R-7*mult x B-mult x A< -16
   · exact .inl h
   have:=wedge16 x c d (mult x U-1).toNat (p:=p) (by omega) wn
   omega
theorem arBound78 (x:F) {A B R M:F[X]}
 (lin:∀n,M.coeff n≠0 → ∃r:ℕ,n=2^r) (one:M.coeff 1≠0)
 (pell:R=A^4+M*B^4) (bn:B≠0):
 mult x R≤4*mult x B+1:=by
 have dp:hasseDeriv 1 R=C (M.coeff 1)*B^4:=by
  have z1 (u:F[X]):hasseDeriv 1 (u^4)=0:=unl 2 1 (by decide) u
  rw[pell,map_add,hasseDeriv_one,derivative_mul,←hasseDeriv_one,z1,z1,
   u7Q M lin 1 (by decide),mul_zero,add_zero,zero_add]
 have mn:=C_ne_zero.mpr one
 have f:=(floor78.refl x R).hd 1
 rw[dp] at f
 have:=f (mul_ne_zero mn (pow_ne_zero 4 bn))
 rw[mult_mul x mn (pow_ne_zero _ bn),mult_C,mult_pow x bn] at this
 omega
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
open Polynomial
noncomputable section
variable {F:Type*} [Field F] [CharP F 2]
local notation (priority := high) "X" => Polynomial.X
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

theorem scaleBill78 (x:F) {A B R H:F[X]} {c d μ:F}
 (an:A≠0) (bn:B≠0) (rn:R≠0) (hn:H≠0) (dn:H.derivative≠0)
 (wn:hasseD 2 A B≠0) (mn:μ≠0)
 (ch:CrossJet c d μ B R (jetP A B R) (jetK A B R))
 (flat:wedge78 c d (jetP A B R)=0)
 {D h e n l u a:ℤ}
 (nd:n≤1) (ll:0≤l) (dis:l+u≤n)
 (dv:2*mult x A=D+2*u+mult x H.derivative)
 (hv:mult x H=a+2*l+h) (rv:mult x R=a+e):
 let J:=jH (jetK A B R) H
 let w:=mult x (hasseD 2 A B)
 let y:=4*e+4*h+w-2*mult x A
 let m:=mult x (j2 c J)-mult x J
 y%4=0 ∧
 (j2 c J≠0 → -4≤m ∧ (y%8≠0 ∨ 0≤m) ∧
  (u≠1 ∨ D≠2 ∨ h≠2 ∨ e≠1 ∨ a≠0 ∨ mult x A≠4 ∨ mult x B≠0 ∨ w≠4 ∨ 8≤m)) ∧
 (j2 c J=0 → y%8=0 ∧
  (D+2*u≠2 ∨ h≠1 ∨ e≠4 ∨ a≠1 ∨ mult x A≠3 ∨ mult x B≠1 ∨ l≠0 ∨ w≠2 ∨ n≠1)):=by
 let K:=jetK A B R
 let J:=jH K H
 let p:=jetP A B R
 have un:jetU A B≠0:=mul_ne_zero an (pow_ne_zero _ bn)
 have pn:p≠0:=mul_ne_zero (pow_ne_zero _ un) (pow_ne_zero _ rn)
 have kn:K≠0:=mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ an) (pow_ne_zero _ bn)) (pow_ne_zero _ rn)) wn
 have jn:J≠0:=mul_ne_zero kn (pow_ne_zero _ hn)
 have vp:mult x p=15*(mult x A+7*mult x B)+2*mult x R:=by
  dsimp only[p,jetP]
  rw[mult_mul x (pow_ne_zero _ un) (pow_ne_zero _ rn),mult_pow x un,mult_pow x rn,
   jetU,mult_mul x an (pow_ne_zero _ bn),mult_pow x bn];norm_num
 have vk:mult x K=14*mult x A+112*mult x B+4*mult x R+mult x (hasseD 2 A B):=by
  have n1:=pow_ne_zero 14 an
  have n2:=pow_ne_zero 112 bn
  have n3:=pow_ne_zero 4 rn
  dsimp only[K,jetK]
  rw[mult_mul x (mul_ne_zero (mul_ne_zero n1 n2) n3) wn,mult_mul x (mul_ne_zero n1 n2) n3,
   mult_mul x n1 n2,mult_pow x an,mult_pow x bn,mult_pow x rn];norm_num
 have vj:mult x J=mult x K+4*mult x H:=by
  dsimp only[J,jH];rw[mult_mul x kn (pow_ne_zero _ hn),mult_pow x hn];norm_num
 dsimp only[J,K,p] at vk vp vj
 obtain ⟨f4,f8,ub⟩:=jHord x ch jn
 dsimp only
 refine ⟨by omega,?_,?_⟩
 · intro nz
   obtain ⟨q,g⟩:=ub nz
   refine ⟨by omega,by omega,?_⟩
   by_contra! bad
   obtain ⟨hu,hD,hh,he,ha,hA,hB,hw,_⟩:=bad
   have gg:=goodO78 x ch flat pn kn hn dn (by omega) (by omega) (by omega) (by omega) nz
   omega
 · intro z
   have:=f8 z
   refine ⟨by omega,?_⟩
   by_contra! bad
   obtain ⟨hu,hh,he,ha,hA,hB,hl,hw,hN⟩:=bad
   exact bad78 x ch kn hn dn flat z (by omega) (by omega) (by omega)
     (by omega) hB (by omega) bn rn mn
end
end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Jet73
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Site
variable {d h e n l u a r A B y s v w z m : ℤ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
theorem local78x1 (p:Site d h e n l u a r A B y s)
 (tr:u3k B u e n a v) (pc:uADE n a e A B) (pair:(A+B)%2=0)
 (extra:v=1 → 2*a+2*u≤e)
 (wlow:A+B-2≤w)
 (w4:(A-B)%4=0 → A+B≤w)
 (mlo:2*(2*(a+e)-7*B-A)-12≤m)
 (mz:2*(a+e)-7*B-A<0 ∨ 0≤m)
 (mh:2*(a+e)-7*B-A≠ -2 ∨ -10≤m)
 (ml:2*(a+e)-7*B-A< -16 ∨ -32≤m):
 31837*(d+2*u)+99999*v≤11582*s+3378*A+11582*(h+l)+14233*w+3378*(5*A+16*B+m):=by
 have h4:(A-B)%4≠0 ∨ A+B≤w:=or_iff_not_imp_left.mpr (fun k=>w4 (by omega))
 obtain ⟨ab,za0,za1,smin⟩:=p.tariff78 tr pc pair
 have ⟨hp,hq⟩:=p.clip73 tr
 have dc:=p.dom73
 have hc:=p.rem73 tr
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 have heq:1≤e ∨ 5*(d+2*u)≤4*A+2*n:=by clear * - hq e0; omega
 have ab2:A≠B ∨ n≠1 ∨ 4*A=a+e:=by
  obtain ⟨t,j⟩:=pc
  clear * - t
  omega
 by_contra! bad
 have cx:27745*A+20989*B+13512*e+13512*a+11582*s+0*l<26046*(d+2*u)+69002+99999*v:=by linarith only[bad,hk,wlow,mlo]
 have ca:34541*A+5*(20989*B+13512*e+13512*a+11582*s+0*l)<449194+447903*v:=by linarith only[cx,hp]
 rcases tr with hv|⟨hv,he,hn,hn',ha⟩
 · clear * - d2 hk nd l0 u0 ap Bn op sn ab hp hc pair h4 wlow hv za0 mlo mz mh ml bad ca cx An d0 e0 dc dis
   have box:(A=0 ∧ B=0) ∨ (A=0 ∧ B=2) ∨ (A=2 ∧ B=0) ∨ (A=4 ∧ B=0) ∨ (A=6 ∧ B=0) ∨ (A=8 ∧ B=0):=by
    clear * - An Bn d0 d2 l0 u0 e0 ap sn hp dc pair ab hv ca cx nd dis
    have xe:d+2*u=2*((d+2*u)/2):=by clear * - d2;omega
    have xmax:(d+2*u)/2≤6:=by clear * - xe hp ca Bn e0 ap sn l0 hv;omega
    have xmin:0≤(d+2*u)/2:=by clear * - d0 u0;omega
    interval_cases (d+2*u)/2 <;> (by_cases bb:B=0 <;> omega)
   rcases box with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · omega
   · omega
   · omega
   · omega
   · omega
   · omega

 specialize extra hv
 have sm:=smin hv
 clear * - hk u0 dis df ab dc pair h4 wlow hv he hn' ha sm extra za1 mlo mz mh ml bad ca cx An Bn d0 d2 l0 e0 ap hp sn nd hn
 have box:(A=1 ∧ B=1) ∨ (A=1 ∧ B=3) ∨ (A=2 ∧ B=2) ∨ (A=3 ∧ B=1) ∨ (A=5 ∧ B=1) ∨ (A=7 ∧ B=1):=by
  clear * - An Bn d0 d2 l0 u0 e0 ap sn hp dc pair ab hv ca cx nd dis he hn ha sm hn'
  have xe:d+2*u=2*((d+2*u)/2):=by clear * - d2;omega
  have xmax:(d+2*u)/2≤12:=by clear * - xe hp ca Bn e0 ap sn l0 hv;omega
  have xmin:0≤(d+2*u)/2:=by clear * - d0 u0;omega
  interval_cases (d+2*u)/2 <;> omega
 rcases box with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 · omega
 · omega
 · omega
 · omega
 · omega
 · omega

end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Site
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Site
variable {d h e n l u a r A B y s v w z m : ℤ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
theorem local78x2 (p:Site d h e n l u a r A B y s)
 (tr:u3k B u e n a v) (pc:uADE n a e A B) (pair:(A+B)%2=0)
 (extra:v=1 → 2*a+2*u≤e)
 (wlow:A+B-2≤w)
 (zn:0≤z) (zsym:2*A+B+2*(a+e)-4≤z)
 (hz08:(B+2*(a+e)-A)%8≠0 ∨ 2*A+B+2*(a+e)≤z)
 (hz28:(B+2*(a+e)-A)%8≠2 ∨ 2*A+B+2*(a+e)-2≤z)
 (y4:(4*e+4*h+w-2*A)%4=0)
 (mlo:-4≤m)
 (mz:(4*e+4*h+w-2*A)%8≠0 ∨ 0≤m)
 (ok:u≠1 ∨ d≠2 ∨ h≠2 ∨ e≠1 ∨ a≠0 ∨ A≠4 ∨ B≠0 ∨ w≠4 ∨ 8≤m):
 4*(39316*(d+2*u)+99999*v)≤4*(7532*e+10001*s+17047*l+17963*A+7532*(h+l)+5649*w+4199*z)+7530*m:=by
 obtain ⟨ab,za0,za1,smin⟩:=p.tariff78 tr pc pair
 have ⟨hp,hq⟩:=p.clip73 tr
 have dc:=p.dom73
 have hc:=p.rem73 tr
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 have heq:1≤e ∨ 5*(d+2*u)≤4*A+2*n:=by clear * - hq e0; omega
 have ab2:A≠B ∨ n≠1 ∨ 4*A=a+e:=by
  obtain ⟨t,j⟩:=pc
  clear * - t
  omega
 by_contra! bad
 have cx:32010*A+9848*B+15930*e+8398*a+10001*s+17047*l<35550*(d+2*u)+35624+99999*v:=by linarith only[bad,hk,wlow,mlo,zsym]
 have ca:17850*A+5*(9848*B+15930*e+8398*a+10001*s+17047*l)<320320+428895*v:=by linarith only[cx,hp]
 rcases tr with hv|⟨hv,he,hn,hn',ha⟩
 · clear * - hk nd l0 u0 ap Bn op sn ab heq hc dc pair wlow hv za0 hz08 zsym zn y4 mlo mz ok bad ca cx An d0 d2 e0 hp dis
   have box:(A=0 ∧ B=0) ∨ (A=0 ∧ B=2) ∨ (A=2 ∧ B=0) ∨ (A=4 ∧ B=0):=by
    clear * - An Bn d0 d2 l0 u0 e0 ap sn hp dc pair ab hv ca cx nd dis heq
    have xe:d+2*u=2*((d+2*u)/2):=by clear * - d2;omega
    have xmax:(d+2*u)/2≤7:=by clear * - xe hp ca Bn e0 ap sn l0 hv;omega
    have xmin:0≤(d+2*u)/2:=by clear * - d0 u0;omega
    interval_cases (d+2*u)/2 <;> (by_cases bb:B=0 <;> omega)
   rcases box with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · have ww:0≤w:=by clear * - wlow y4;omega
     by_cases t:1≤e+h+l
     · clear * - ww hk d0 u0 t bad hv zn mlo sn dc l0;omega
     have t0:e=0 ∧ h+l=0:=by clear * - t e0 hk d0 u0;omega
     by_cases t1:l=0 <;> by_cases t2:w=0 <;> omega
   · omega
   · by_cases ee:e=0 <;> by_cases aa:a=0 <;> by_cases uu:u=0 <;> by_cases ww:w=0 <;> omega
   · by_cases ee:e=0 <;> by_cases aa:a=0 <;> by_cases uu:u=0 <;> omega

 specialize extra hv
 have sm:=smin hv
 clear * - hk l0 u0 dis df ab hp wlow hv he hn' ha sm extra za1 hz08 hz28 zsym y4 mlo mz bad ca cx An Bn d0 d2 e0 ap dc sn nd hn pair
 have box:(A=1 ∧ B=1) ∨ (A=1 ∧ B=3) ∨ (A=2 ∧ B=2) ∨ (A=3 ∧ B=1) ∨ (A=5 ∧ B=1) ∨ (A=7 ∧ B=1):=by
  clear * - An Bn d0 d2 l0 u0 e0 ap sn hp dc pair ab hv ca cx nd dis he hn ha sm hn' extra
  have xe:d+2*u=2*((d+2*u)/2):=by clear * - d2;omega
  have xmax:(d+2*u)/2≤11:=by clear * - xe hp ca Bn e0 ap sn l0 hv he hn ha u0;omega
  have xmin:0≤(d+2*u)/2:=by clear * - d0 u0;omega
  interval_cases (d+2*u)/2 <;> (by_cases bb:B=1 <;> omega)
 rcases box with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 · omega
 · omega
 · omega
 · grind only
 · omega
 · omega

end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Site
namespace ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Site
variable {d h e n l u a r A B y s v w z m : ℤ}
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
theorem local78x3 (p:Site d h e n l u a r A B y s)
 (tr:u3k B u e n a v) (pc:uADE n a e A B) (pair:(A+B)%2=0)
 (extra:v=1 → 2*a+2*u≤e)
 (wlow:A+B-2≤w)
 (zn:0≤z) (zsym:2*A+B+2*(a+e)-4≤z)
 (hz08:(B+2*(a+e)-A)%8≠0 ∨ 2*A+B+2*(a+e)≤z)
 (hz28:(B+2*(a+e)-A)%8≠2 ∨ 2*A+B+2*(a+e)-2≤z)
 (rr:a+e≤4*B+1)
 (y8:(4*e+4*h+w-2*A)%8=0)
 (nok:d+2*u≠2 ∨ h≠1 ∨ e≠4 ∨ a≠1 ∨ A≠3 ∨ B≠1 ∨ l≠0 ∨ w≠2 ∨ n≠1):
 26219*(d+2*u)+99999*v+11815*e+9721*A≤7630*s+27074*l+19446*(h+l)+17973*w+7470*z:=by
 obtain ⟨ab,za0,za1,smin⟩:=p.tariff78 tr pc pair
 have ⟨hp,hq⟩:=p.clip73 tr
 have dc:=p.dom73
 have hc:=p.rem73 tr
 obtain ⟨d0,d2,hk,e0,nd,l0,u0,dis,ap,rp,An,Bn,df,eq,co,off,pole,out,odd,ev,op,sn,mk⟩:=p
 have heq:1≤e ∨ 5*(d+2*u)≤4*A+2*n:=by clear * - hq e0; omega
 have ab2:A≠B ∨ n≠1 ∨ 4*A=a+e:=by
  obtain ⟨t,j⟩:=pc
  clear * - t
  omega
 by_contra! bad
 have cx:23192*A+25443*B+3125*e+14940*a+7630*s+27074*l<16496*(d+2*u)+65826+99999*v:=by linarith only[bad,hk,wlow,zsym]
 have ca:49976*A+5*(25443*B+3125*e+14940*a+7630*s+27074*l)<395114+467003*v:=by linarith only[cx,hp]
 rcases tr with hv|⟨hv,he,hn,hn',ha⟩
 · clear * - d2 hk e0 l0 ap sn ab hp heq hc pair wlow hv rr hz08 zsym zn y8 bad ca cx An Bn d0 u0 dc nd dis
   have box:(A=0 ∧ B=0) ∨ (A=0 ∧ B=2) ∨ (A=1 ∧ B=1) ∨ (A=2 ∧ B=0) ∨ (A=4 ∧ B=0):=by
    clear * - An Bn d0 d2 l0 u0 e0 ap sn hp dc pair ab hv ca cx nd dis
    have hb:B≤3:=by clear * - ca Bn An l0 e0 ap sn hv;omega
    interval_cases B <;> (by_cases h9:A≤9 <;> omega)
   rcases box with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
   · have ee:e≤1:=by omega
     have ww:0≤w:=by clear * - wlow y8;omega
     have hh:h+l≥0:=by clear * - hk d0 u0;omega
     have low:e≤l+(h+l)+w:=by clear * - y8 e0 ee l0 hh ww; by_cases hl:l=0 <;> by_cases hx:h+l=0 <;> by_cases wz:w=0 <;> omega
     clear * - ww hh low e0 bad dc d0 u0 hv l0 sn zn ap
     omega
   · omega
   · omega
   · grind only
   · omega

 specialize extra hv
 have sm:=smin hv
 clear * - hk l0 u0 ab dc pair wlow hv hn' ha sm extra ab2 za1 hz08 hz28 zsym y8 nok bad ca cx An Bn d0 d2 e0 ap hp sn nd dis hn he
 have box:(A=1 ∧ B=1) ∨ (A=1 ∧ B=3) ∨ (A=2 ∧ B=2) ∨ (A=3 ∧ B=1) ∨ (A=5 ∧ B=1) ∨ (A=7 ∧ B=1) ∨ (A=2 ∧ B=4) ∨ (A=4 ∧ B=2):=by
  clear * - An Bn d0 d2 l0 u0 e0 ap sn hp dc pair ab hv ca cx nd dis he hn ha sm hn'
  have hb:B≤5:=by clear * - ca Bn An l0 e0 ap sn hv ha hn u0 he;omega
  interval_cases B <;> (by_cases h9:A≤9 <;> omega)
 rcases box with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
 · grind only
 · grind only
 · omega
 · grind only
 · omega
 · omega
 · omega
 · omega

end ProximityPrize.SubmissionBinaryLower.ubQ.ub2.Site
