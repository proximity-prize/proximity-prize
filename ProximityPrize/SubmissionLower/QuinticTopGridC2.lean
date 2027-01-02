import ProximityPrize.SubmissionLower.QuinticSearch20
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 44000
set_option synthInstance.maxHeartbeats 180000
private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace ahk.Geo.ahm.ahl.vgh
open ahk.nTd
def estimate20(M D T s h:ℕ):ℕ:=
 force D fun d=>force T fun t=>
 if Nat.blt d 2130706433 then
  force (Nat.mul d t) fun K=>search d t K M s 144 h 0 0
 else Page.aPM
theorem estimate20_bound(M D T s h:ℕ):
  ∃z,model M D T s 144 h z 0≤estimate20 M D T s h:=by
 simp only[estimate20,nTf]
 split
 · next hx=>
   obtain⟨z,_,hz⟩:=model_bound (M:=M) (s:=s) (T:=T) (h:=h) (n:=144) (p:=0) (q:=0)
    (D:=D) (Nat.blt_eq.mp hx) 0
   exact⟨z,hz⟩
 · refine⟨1,?_⟩
   change model M D T s (143+1) h 1 0≤_
   rw[model,if_pos rfl,angle]
   split<;>simp
end ahk.Geo.ahm.ahl.vgh
namespace ahk.Geo.ahm.ahl
namespace Page.Auto20
open ahk.Geo.ahm.ahl.vgh
open ahk.nTd
def edge20(a:Page)(i:ℕ):=min (a.D-5*i) ((a.W-i)/2)
def data20(a:Page)(i j:ℕ):ℕ×ℕ:=
 let d:=edge20 a i-j
 let x:=a.D-5*i-j
 let y:=a.W-i-2*j
 let g:=min (y+(d-j)) (x+2*d)
 (x+4*g,a.B+a.hi*(g-i)-a.lo*(i-g))
abbrev sane20(a:Page):=a.top=1336∧0<a.step∧a.c=1∧a.W≤a.τ
private theorem dfI(a:Page)(h:sane20 a)(i j n m z aE7:ℕ):
  a.scan i j n m z aE7 =
   model a.M (data20 a i j).1 (data20 a i j).2 a.step n (a.cut+m+1) z aE7:=by
 have ht:a.top=1336:=h.1
 have hp:a.kgt=(page a.M).kgt:=by
  funext D T u l
  simp only[kgt,ahk.Geo.ahm.ahl.Page.kgt,page,ht]<;>rfl
 have hs (m l:ℕ):a.anp i j m (edge20 a i-j) l =
   angle a.M (data20 a i j).1 (data20 a i j).2 (a.cut+m+1) l:=by
  unfold anp
  simp only[hp]
  rfl
 have he (m:ℕ):
   min (min (a.D-5*i) ((a.W-i)/2)-j) ((a.τ*(m+a.step)-1)/a.c)=edge20 a i-j:=by
  have hτ:=h.2.2.2
  have hs':=h.2.1
  have hm:=Nat.mul_le_mul_left a.τ (show 1≤m+a.step by omega)
  rw[h.2.2.1,Nat.div_one]
  unfold edge20
  rw[min_eq_left (by omega)]
 unfold edge20 at hs he
 induction n generalizing m z aE7 with
 | zero=>rfl
 | succ n ih=>
  simp only[scan,model,he,hs,ih]
  rw[show a.cut+(m+a.step)+1=a.cut+m+1+a.step by omega]
  all_goals rfl
private def line20(a:Page)(i:ℕ):ℕ→ℕ→ℕ
 | 0,j=>if edge20 a i<j then 0 else aPM
 | n+1,j=>
  let data:=data20 a i j
  let x:=estimate20 a.M data.1 data.2 a.step (a.cut+1)
  let nx:=min a.di (a.stop-i)
  let ny:=min a.dj (edge20 a i+1-j)
  Nat.add (Nat.mul (Nat.mul x nx) ny) (force (j+a.dj) fun j=>line20 a i n j)
private theorem line20_bound(a:Page)(h:sane20 a)(i n j:ℕ):
  ∃ws,a.row i j ws≤line20 a i n j:=by
 induction n generalizing j with
 | zero=>exact⟨[],le_rfl⟩
 | succ n ih=>
  obtain⟨xs,hxs⟩:=ih (j+a.dj)
  obtain⟨z,hz⟩:=estimate20_bound a.M (data20 a i j).1 (data20 a i j).2 a.step (a.cut+1)
  refine⟨z::xs,?_⟩
  rw[row,dfI a h]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hz)) hxs
def ledger20(a:Page):ℕ→ℕ→ℕ
 | 0,_=>0
 | n+1,i=>Nat.add (line20 a i (edge20 a i/a.dj+1) 0)
   (force (i+a.di) fun i=>ledger20 a n i)
private theorem ledger20_bound(a:Page)(h:sane20 a)(n i:ℕ):
  ∃ws:List (List ℕ),ws.length=n∧a.rows i ws≤ledger20 a n i:=by
 induction n generalizing i with
 | zero=>exact⟨[],rfl,le_rfl⟩
 | succ n ih=>
  obtain⟨ws,hw,hq⟩:=ih (i+a.di)
  obtain⟨ts,ht⟩:=line20_bound a h i (edge20 a i/a.dj+1) 0
  exact⟨ts::ws,by simp only[List.length_cons,hw],Nat.add_le_add ht hq⟩
end Page.Auto20
theorem Page.d06.auto20{a:Page}{i j v:ℕ}(n:ℕ)
  (h:Page.Auto20.sane20 a∧Page.Auto20.ledger20 a n i≤v∧v<Page.aPM ∧
   i≤j∧j≤a.stop∧j≤ i+a.di*n):Page.d06 a i j v:=by
 obtain⟨ha,hv,hv',hi,hj,hn⟩:=h
 obtain⟨w,hw,ht⟩:=Page.Auto20.ledger20_bound a ha n i
 exact Page.d06.gather w ⟨ht.trans hv,hv',ha.2.1,hi,hj,hw.symm ▸ hn⟩
end ahk.Geo.ahm.ahl
namespace ahk.Geo.ahm.ahl.d32
namespace Page.Auto20
open ahk.Geo.ahm.ahl.vgh
open ahk.nTd
def edge20(a:Page)(i:ℕ):=min (a.D-5*i) ((a.W-i)/2)
def data20(a:Page)(i j:ℕ):ℕ×ℕ:=
 (a.gbv i j,a.nTj i j)
abbrev sane20(a:Page):=a.top=1336∧0<a.step∧True
private theorem dfI(a:Page)(h:sane20 a)(i j n m z aE7:ℕ):
  a.scan i j n m z aE7 =
   model a.M (data20 a i j).1 (data20 a i j).2 a.step n (a.cut+m+1) z aE7:=by
 have ht:a.top=1336:=h.1
 have hp:a.kgt=(page a.M).kgt:=by
  funext D T u l
  simp only[kgt,ahk.Geo.ahm.ahl.Page.kgt,page,ht]<;>rfl
 have hs (m l:ℕ):a.anp i j m l =
   angle a.M (data20 a i j).1 (data20 a i j).2 (a.cut+m+1) l:=by
  unfold anp
  simp only[hp]
  rfl
 induction n generalizing m z aE7 with
 | zero=>rfl
 | succ n ih=>
  simp only[scan,model,hs,ih]
  rw[show a.cut+(m+a.step)+1=a.cut+m+1+a.step by omega]
  all_goals rfl
private def line20(a:Page)(i:ℕ):ℕ→ℕ→ℕ
 | 0,j=>if edge20 a i<j then 0 else aPM
 | n+1,j=>
  let data:=data20 a i j
  let x:=estimate20 a.M data.1 data.2 a.step (a.cut+1)
  let nx:=min a.di (a.stop-i)
  let ny:=min a.dj (edge20 a i+1-j)
  Nat.add (Nat.mul (Nat.mul x nx) ny) (force (j+a.dj) fun j=>line20 a i n j)
private theorem line20_bound(a:Page)(h:sane20 a)(i n j:ℕ):
  ∃ws,a.row i j ws≤line20 a i n j:=by
 induction n generalizing j with
 | zero=>exact⟨[],le_rfl⟩
 | succ n ih=>
  obtain⟨xs,hxs⟩:=ih (j+a.dj)
  obtain⟨z,hz⟩:=estimate20_bound a.M (data20 a i j).1 (data20 a i j).2 a.step (a.cut+1)
  refine⟨z::xs,?_⟩
  rw[row,dfI a h]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hz)) hxs
def ledger20(a:Page):ℕ→ℕ→ℕ
 | 0,_=>0
 | n+1,i=>Nat.add (line20 a i (edge20 a i/a.dj+1) 0)
   (force (i+a.di) fun i=>ledger20 a n i)
private theorem ledger20_bound(a:Page)(h:sane20 a)(n i:ℕ):
  ∃ws:List (List ℕ),ws.length=n∧a.rows i ws≤ledger20 a n i:=by
 induction n generalizing i with
 | zero=>exact⟨[],rfl,le_rfl⟩
 | succ n ih=>
  obtain⟨ws,hw,hq⟩:=ih (i+a.di)
  obtain⟨ts,ht⟩:=line20_bound a h i (edge20 a i/a.dj+1) 0
  exact⟨ts::ws,by simp only[List.length_cons,hw],Nat.add_le_add ht hq⟩
end Page.Auto20
theorem Page.d06.auto20{a:Page}{i j v:ℕ}(n:ℕ)
  (h:Page.Auto20.sane20 a∧Page.Auto20.ledger20 a n i≤v∧v<Page.aPM ∧
   i≤j∧j≤a.stop∧j≤ i+a.di*n):Page.d06 a i j v:=by
 obtain⟨ha,hv,hv',hi,hj,hn⟩:=h
 obtain⟨w,hw,ht⟩:=Page.Auto20.ledger20_bound a ha n i
 exact Page.d06.gather w ⟨ht.trans hv,hv',ha.2.1,hi,hj,hw.symm ▸ hn⟩
end ahk.Geo.ahm.ahl.d32
end
section
set_option backward.isDefEq.respectTransparency false
section
namespace ahk.Geo.ahm.ahl.d32.d5j.dQA.rua.aAv
theorem rBW:rxy.d06 540 720 431646649702583704704000:=
 Page.d06.auto20 1 Kq
theorem rBX:rxy.d06 720 900 398936724299553367509120:=
 Page.d06.auto20 1 Kq
theorem rBY:rxy.d06 900 1080 368078693414153612515200:=
 Page.d06.auto20 1 Kq
theorem rFC:rxy.d06 1080 1260 339036985166593626086400:=
 Page.d06.auto20 1 Kq
theorem rFD:rxy.d06 1260 1440 311723099609733120407040:=
 Page.d06.auto20 1 Kq
theorem rFE:rxy.d06 1440 1800 548031903438916190718720:=
 Page.d06.auto20 2 Kq
theorem rFF:rxy.d06 1800 2160 457761730687272572077440:=
 Page.d06.auto20 2 Kq
theorem rFv:rxy.d06 2160 2520 378973851073256631225600:=
 Page.d06.auto20 2 Kq
theorem rFw:rxy.d06 2520 2880 310612664755350681494400:=
 Page.d06.auto20 2 Kq
theorem rFx:rxy.d06 2880 3420 358358431761492298012800:=
 Page.d06.auto20 3 Kq
theorem rFy:rxy.d06 3420 3960 254185272836240415667200:=
 Page.d06.auto20 3 Kq
theorem rFz:rxy.d06 3960 4680 218032464352737952512000:=
 Page.d06.auto20 4 Kq
theorem rFA:rxy.d06 4680 5940 171800737871151555129600:=
 Page.d06.auto20 7 Kq
theorem rFB:rxy.d06 5940 7401 41143586672064944793600:=
 Page.d06.auto20 9 Kq
theorem rBZ:rxz.d06 0 144 453490612912029317937408:=
 Page.d06.auto20 1 Kq
theorem rB0:rxz.d06 144 288 427166824986918772830720:=
 Page.d06.auto20 1 Kq
theorem rB5:rxz.d06 288 432 401949434133511974319680:=
 Page.d06.auto20 1 Kq
theorem rB6:rxz.d06 432 576 377836513280508152566080:=
 Page.d06.auto20 1 Kq
theorem rB7:rxz.d06 576 720 354834575653266771660864:=
 Page.d06.auto20 1 Kq
theorem rB8:rxz.d06 720 864 332866212813067948160832:=
 Page.d06.auto20 1 Kq
theorem rB9:rxz.d06 864 1008 311945960800204201044864:=
 Page.d06.auto20 1 Kq
theorem rCa:rxz.d06 1008 1152 291993222051168995864448:=
 Page.d06.auto20 1 Kq
theorem rCb:rxz.d06 1152 1296 273004250688465671638080:=
 Page.d06.auto20 1 Kq
theorem rCc:rxz.d06 1296 1440 254942225271670889453760:=
 Page.d06.auto20 1 Kq
theorem rB1:rxz.d06 1440 1584 237769839689160535308864:=
 Page.d06.auto20 1 Kq
theorem rB2:rxz.d06 1584 1728 221477316474403215698688:=
 Page.d06.auto20 1 Kq
theorem rB3:rxz.d06 1728 1872 206022145568038006717440:=
 Page.d06.auto20 1 Kq
theorem rB4:rxz.d06 1872 2016 191373019858867298768640:=
 Page.d06.auto20 1 Kq
theorem rFG:rxz.d06 2016 2160 177517097594598943060992:=
 Page.d06.auto20 1 Kq
theorem rFH:rxz.d06 2160 2304 164402561022467866721280:=
 Page.d06.auto20 1 Kq
theorem rFI:rxz.d06 2304 2592 292363139677183552051200:=
 Page.d06.auto20 2 Kq
theorem rFJ:rxz.d06 2592 2880 248309092778572676358144:=
 Page.d06.auto20 2 Kq
theorem rFK:rxz.d06 2880 3168 209367414727884139023360:=
 Page.d06.auto20 2 Kq
theorem rFL:rxz.d06 3168 3456 175110999023988741547008:=
 Page.d06.auto20 2 Kq
theorem rFM:rxz.d06 3456 3744 145163506807438884172800:=
 Page.d06.auto20 2 Kq
theorem rFN:rxz.d06 3744 4176 170141588624795675424768:=
 Page.d06.auto20 3 Kq
theorem rFO:rxz.d06 4176 4608 123412970407202200940544:=
 Page.d06.auto20 3 Kq
theorem rFP:rxz.d06 4608 5184 109247758772069719775232:=
 Page.d06.auto20 4 Kq
theorem rFQ:rxz.d06 5184 6048 84084620423706785304576:=
 Page.d06.auto20 6 Kq
theorem rFR:rxz.d06 6048 7401 32281284237992028804096:=
 Page.d06.auto20 10 Kq
theorem rCd:rxA.d06 0 107 326295273501320827802120:=
 Page.d06.auto20 1 Kq
theorem rCe:rxA.d06 107 214 311689106522959907400736:=
 Page.d06.auto20 1 Kq
theorem rCp:rxA.d06 214 321 297578927563700929258016:=
 Page.d06.auto20 1 Kq
theorem rCr:rxA.d06 321 428 283942429652700371472342:=
 Page.d06.auto20 1 Kq
theorem rCs:rxA.d06 428 535 270747789399623161554600:=
 Page.d06.auto20 1 Kq
theorem rCt:rxA.d06 535 642 258069484307783186020448:=
 Page.d06.auto20 1 Kq
theorem rCu:rxA.d06 642 749 245781427660805001482056:=
 Page.d06.auto20 1 Kq
theorem rCv:rxA.d06 749 856 233964130643824877194188:=
 Page.d06.auto20 1 Kq
theorem rCw:rxA.d06 856 963 222548766812696610842720:=
 Page.d06.auto20 1 Kq
theorem rCx:rxA.d06 963 1070 211577338929203906949168:=
 Page.d06.auto20 1 Kq
theorem rCf:rxA.d06 1070 1177 200984658823204576058136:=
 Page.d06.auto20 1 Kq
theorem rCg:rxA.d06 1177 1284 190821333895793922884042:=
 Page.d06.auto20 1 Kq
theorem rCh:rxA.d06 1284 1391 181011051541744219104036:=
 Page.d06.auto20 1 Kq
theorem rCi:rxA.d06 1391 1498 171601314289720001420832:=
 Page.d06.auto20 1 Kq
theorem rCj:rxA.d06 1498 1605 162542219640214810602024:=
 Page.d06.auto20 1 Kq
theorem rCk:rxA.d06 1605 1712 153861939026935750801512:=
 Page.d06.auto20 1 Kq
theorem rCl:rxA.d06 1712 1819 145501558668014932319328:=
 Page.d06.auto20 1 Kq
theorem rCm:rxA.d06 1819 1926 137508663928323360702624:=
 Page.d06.auto20 1 Kq
theorem rCn:rxA.d06 1926 2033 129825502437387703789920:=
 Page.d06.auto20 1 Kq
theorem rCo:rxA.d06 2033 2140 122483882715880524764856:=
 Page.d06.auto20 1 Kq
theorem rCq:rxA.d06 2140 2247 115427147099931663172176:=
 Page.d06.auto20 1 Kq
theorem rFS:rxA.d06 2247 2354 108701469199891125992448:=
 Page.d06.auto20 1 Kq
theorem rFT:rxA.d06 2354 2461 102250367403274812273720:=
 Page.d06.auto20 1 Kq
end ahk.Geo.ahm.ahl.d32.d5j.dQA.rua.aAv
end
section
namespace ahk.Geo.ahm.ahl.d32.d5j.dQA.rua.aAv
theorem rFU:rxA.d06 2461 2568 96105791037522932102808:=
 Page.d06.auto20 1 Kq
theorem rFV:rxA.d06 2568 2675 90217510114650137534112:=
 Page.d06.auto20 1 Kq
theorem rFW:rxA.d06 2675 2782 84614265344829852772896:=
 Page.d06.auto20 1 Kq
theorem rFX:rxA.d06 2782 2889 79259536023842494026672:=
 Page.d06.auto20 1 Kq
theorem rFY:rxA.d06 2889 2996 74176837541570058150744:=
 Page.d06.auto20 1 Kq
theorem rFZ:rxA.d06 2996 3103 69322795804701752432784:=
 Page.d06.auto20 1 Kq
theorem rF0:rxA.d06 3103 3317 125052662728210705707408:=
 Page.d06.auto20 2 Kq
theorem rF1:rxA.d06 3317 3531 108423426959961415505616:=
 Page.d06.auto20 2 Kq
theorem rF2:rxA.d06 3531 3745 93478499359930856546088:=
 Page.d06.auto20 2 Kq
theorem rF3:rxA.d06 3745 3959 80111991965182398875976:=
 Page.d06.auto20 2 Kq
theorem rF4:rxA.d06 3959 4173 68204998490002300311672:=
 Page.d06.auto20 2 Kq
theorem rF5:rxA.d06 4173 4494 82933508328879837420120:=
 Page.d06.auto20 3 Kq
theorem rF6:rxA.d06 4494 4815 63319571234251179921360:=
 Page.d06.auto20 3 Kq
theorem rF7:rxA.d06 4815 5243 60154687367287407917400:=
 Page.d06.auto20 4 Kq
theorem rF8:rxA.d06 5243 5778 46291938796560436362600:=
 Page.d06.auto20 5 Kq
theorem rF9:rxA.d06 5778 6634 32801146515946903210032:=
 Page.d06.auto20 8 Kq
theorem rGa:rxA.d06 6634 7401 5348498373701594497680:=
 Page.d06.auto20 8 Kq
theorem rCy:rxE.d06 0 7401 4729704676011610871960776:=
 Page.d06.auto20 12 Kq
theorem rCz:rxF.d06 0 5850 5153123725505151967206900:=
 Page.d06.auto20 13 Kq
theorem rGb:rxF.d06 5850 7401 85114206630099844533648:=
 Page.d06.auto20 4 Kq
theorem rCA:rxG.d06 0 1505 2991571912004815907723676:=
 Page.d06.auto20 5 Kq
theorem rCB:rxG.d06 1505 4214 2154245799785054899145908:=
 Page.d06.auto20 9 Kq
theorem rGc:rxG.d06 4214 7401 388531918809908506763160:=
 Page.d06.auto20 11 Kq
theorem rCC:rxH.d06 0 1435 3022389874096394225551582:=
 Page.d06.auto20 5 Kq
theorem rCD:rxH.d06 1435 3731 2093768866062138540088856:=
 Page.d06.auto20 8 Kq
theorem rGd:rxH.d06 3731 7401 552077210958561782148032:=
 Page.d06.auto20 13 Kq
theorem rCE:rxI.d06 0 606 1484566172072788554082664:=
 Page.d06.auto20 3 Kq
theorem rCF:rxI.d06 606 1414 1457290635385169547108712:=
 Page.d06.auto20 4 Kq
theorem rCG:rxI.d06 1414 2424 1180727747638810661988624:=
 Page.d06.auto20 5 Kq
theorem rGe:rxI.d06 2424 3838 852845123710604014666448:=
 Page.d06.auto20 7 Kq
theorem rGf:rxI.d06 3838 7401 418005153232982260142800:=
 Page.d06.auto20 18 Kq
theorem rCH:rxJ.d06 0 940 2176438522322195577580120:=
 Page.d06.auto20 4 Kq
theorem rCI:rxJ.d06 940 2115 1677032521028363054460480:=
 Page.d06.auto20 5 Kq
theorem rCJ:rxJ.d06 2115 3995 1193351334641194132130560:=
 Page.d06.auto20 8 Kq
theorem rGg:rxJ.d06 3995 7401 347365572812709236606560:=
 Page.d06.auto20 15 Kq
theorem rCK:rxK.d06 0 600 1549524285151979709113600:=
 Page.d06.auto20 3 Kq
theorem rCL:rxK.d06 600 1400 1512268124074251813598400:=
 Page.d06.auto20 4 Kq
theorem rCM:rxK.d06 1400 2400 1215156824934573772243200:=
 Page.d06.auto20 5 Kq
theorem rGh:rxK.d06 2400 3800 866570166504101609971200:=
 Page.d06.auto20 7 Kq
theorem rGi:rxK.d06 3800 7401 414239585681305703404800:=
 Page.d06.auto20 19 Kq
theorem rCN:rxL.d06 0 332 942095914325467732823968:=
 Page.d06.auto20 2 Kq
theorem rCO:rxL.d06 332 830 1178509371370845840560328:=
 Page.d06.auto20 3 Kq
theorem rCP:rxL.d06 830 1328 935538724351491056149320:=
 Page.d06.auto20 3 Kq
theorem rCQ:rxL.d06 1328 1826 731783713720927087782936:=
 Page.d06.auto20 3 Kq
theorem rGj:rxL.d06 1826 2490 718470734366348007574704:=
 Page.d06.auto20 4 Kq
theorem rGk:rxL.d06 2490 3320 582599390115114508542672:=
 Page.d06.auto20 5 Kq
theorem rGl:rxL.d06 3320 4648 457016206076746558098024:=
 Page.d06.auto20 8 Kq
theorem rGm:rxL.d06 4648 7401 174454938003713437002696:=
 Page.d06.auto20 17 Kq
theorem rCR:rxP.d06 0 7401 3962694686204179793002606:=
 Page.d06.auto20 10 Kq
theorem rCS:rxQ.d06 0 7401 4452622803300553014771000:=
 Page.d06.auto20 13 Kq
theorem rCT:rxR.d06 0 7401 4366787708052260323775782:=
 Page.d06.auto20 18 Kq
end ahk.Geo.ahm.ahl.d32.d5j.dQA.rua.aAv
end
section
namespace ahk.Geo.ahm.ahl.d32.d5j.dQA.rua.aAv
theorem rCU:rxS.d06 0 6285 4506967519900551342659520:=
 Page.d06.auto20 15 Kq
theorem rGn:rxS.d06 6285 7401 17738207363519558532990:=
 Page.d06.auto20 3 Kq
theorem rCV:rxT.d06 0 2345 3646341556056652306345900:=
 Page.d06.auto20 7 Kq
theorem rCW:rxT.d06 2345 7401 1187811996284110580072190:=
 Page.d06.auto20 16 Kq
theorem rCX:rxU.d06 0 3610 3951168864011096955115712:=
 Page.d06.auto20 10 Kq
theorem rGo:rxU.d06 3610 7401 355606410050433198570456:=
 Page.d06.auto20 11 Kq
theorem rCY:rxV.d06 0 2616 3640246751544466041278814:=
 Page.d06.auto20 8 Kq
theorem rCZ:rxV.d06 2616 7401 827648664779262045428370:=
 Page.d06.auto20 15 Kq
theorem rC0:rxW.d06 0 1746 3033816428095442762056752:=
 Page.d06.auto20 6 Kq
theorem rC1:rxW.d06 1746 6402 1580390119489177151522064:=
 Page.d06.auto20 16 Kq
theorem rGp:rxW.d06 6402 7401 6647024291673865567392:=
 Page.d06.auto20 4 Kq
end ahk.Geo.ahm.ahl.d32.d5j.dQA.rua.aAv
end
end
section
set_option backward.isDefEq.respectTransparency false
section
namespace ahk.Geo.ahm.ahl.d32.d5j.dQA.rua.aAv
theorem rzk:rxg.d06 0 7215 30108050818057742812997160:=
 Page.d06.auto20 13 Kq
theorem rC2:rxg.d06 7215 10401 1503986248938240629275596:=
 Page.d06.auto20 6 Kq
theorem rzl:rxh.d06 0 1290 11540977292290765161653600:=
 Page.d06.auto20 3 Kq
theorem rzm:rxh.d06 1290 3010 10316608071574144925659000:=
 Page.d06.auto20 4 Kq
theorem rzn:rxh.d06 3010 5590 7998504191985339360897700:=
 Page.d06.auto20 6 Kq
theorem rC3:rxh.d06 5590 10401 3424218884964506548031900:=
 Page.d06.auto20 12 Kq
theorem rzo:rxi.d06 0 238 2756892853750771877192352:=
 Page.d06.auto20 1 Kq
theorem rzp:rxi.d06 238 476 2590509835834090785184024:=
 Page.d06.auto20 1 Kq
theorem rzq:rxi.d06 476 714 2431301158856898145875904:=
 Page.d06.auto20 1 Kq
theorem rzr:rxi.d06 714 1190 4413488855441908245696448:=
 Page.d06.auto20 2 Kq
theorem rzs:rxi.d06 1190 1666 3860155247170677789052208:=
 Page.d06.auto20 2 Kq
theorem rzt:rxi.d06 1666 2142 3358788468332669286980856:=
 Page.d06.auto20 2 Kq
theorem rzu:rxi.d06 2142 2618 2905967966017956569479344:=
 Page.d06.auto20 2 Kq
theorem rzv:rxi.d06 2618 3094 2498985087948136882286024:=
 Page.d06.auto20 2 Kq
theorem rzw:rxi.d06 3094 3808 3077620160215494763990288:=
 Page.d06.auto20 3 Kq
theorem rC8:rxi.d06 3808 4522 2389097050261731234283432:=
 Page.d06.auto20 3 Kq
theorem rC4:rxi.d06 4522 5474 2316493427641200567132744:=
 Page.d06.auto20 4 Kq
theorem rC5:rxi.d06 5474 6664 1834079480276289671232864:=
 Page.d06.auto20 5 Kq
theorem rC6:rxi.d06 6664 8330 1259878153304401676069640:=
 Page.d06.auto20 7 Kq
theorem rC7:rxi.d06 8330 10401 415284059836313681925960:=
 Page.d06.auto20 9 Kq
theorem rzx:rxj.d06 0 214 2604938141367047665029600:=
 Page.d06.auto20 1 Kq
theorem rzy:rxj.d06 214 428 2457620397453759470355084:=
 Page.d06.auto20 1 Kq
theorem rzz:rxj.d06 428 642 2316610697867643492521176:=
 Page.d06.auto20 1 Kq
theorem rzA:rxj.d06 642 856 2181664287526407647912972:=
 Page.d06.auto20 1 Kq
theorem rzB:rxj.d06 856 1070 2052513416619032024642624:=
 Page.d06.auto20 1 Kq
theorem rzC:rxj.d06 1070 1284 1928945868659098066681228:=
 Page.d06.auto20 1 Kq
theorem rzD:rxj.d06 1284 1498 1811006528092858950396208:=
 Page.d06.auto20 1 Kq
theorem rzE:rxj.d06 1498 1926 3289063113611261194728920:=
 Page.d06.auto20 2 Kq
theorem rzF:rxj.d06 1926 2354 2879210215196121045792396:=
 Page.d06.auto20 2 Kq
theorem rDh:rxj.d06 2354 2782 2507921938203701399916992:=
 Page.d06.auto20 2 Kq
theorem rC9:rxj.d06 2782 3210 2172620645143245943454116:=
 Page.d06.auto20 2 Kq
theorem rDa:rxj.d06 3210 3638 1871323600741161635666488:=
 Page.d06.auto20 2 Kq
theorem rDb:rxj.d06 3638 4280 2310314920424127197719468:=
 Page.d06.auto20 3 Kq
theorem rDc:rxj.d06 4280 4922 1800233153839779253112648:=
 Page.d06.auto20 3 Kq
theorem rDd:rxj.d06 4922 5778 1755840029866320129526728:=
 Page.d06.auto20 4 Kq
theorem rDe:rxj.d06 5778 6848 1405195309875605996135380:=
 Page.d06.auto20 5 Kq
theorem rDf:rxj.d06 6848 8346 987730742125033757761252:=
 Page.d06.auto20 7 Kq
theorem rDg:rxj.d06 8346 10401 359651936600264802057612:=
 Page.d06.auto20 10 Kq
theorem rzG:rxk.d06 0 245 2754493490360631079815720:=
 Page.d06.auto20 1 Kq
theorem rzH:rxk.d06 245 735 4962493760738310705073970:=
 Page.d06.auto20 2 Kq
theorem rzI:rxk.d06 735 1225 4294255280371002849087080:=
 Page.d06.auto20 2 Kq
theorem rzJ:rxk.d06 1225 1715 3694472048244500404427000:=
 Page.d06.auto20 2 Kq
theorem rzK:rxk.d06 1715 2205 3158704455186591104938690:=
 Page.d06.auto20 2 Kq
theorem rzL:rxk.d06 2205 2695 2682137488408203262856370:=
 Page.d06.auto20 2 Kq
theorem rzM:rxk.d06 2695 3430 3248584584478180061152220:=
 Page.d06.auto20 3 Kq
theorem rDk:rxk.d06 3430 4165 2466299399284138594936130:=
 Page.d06.auto20 3 Kq
theorem rDl:rxk.d06 4165 5145 2323848020946026158278660:=
 Page.d06.auto20 4 Kq
theorem rDm:rxk.d06 5145 6370 1762531835110246427744440:=
 Page.d06.auto20 5 Kq
theorem rDi:rxk.d06 6370 8330 1209061950806302317878440:=
 Page.d06.auto20 8 Kq
theorem rDj:rxk.d06 8330 10401 262635643139162223125370:=
 Page.d06.auto20 9 Kq
theorem rzN:rxl.d06 0 192 2264946866838328320357120:=
 Page.d06.auto20 1 Kq
theorem rzO:rxl.d06 192 384 2143289765809674124936704:=
 Page.d06.auto20 1 Kq
theorem rzP:rxl.d06 384 576 2026610083498317749425152:=
 Page.d06.auto20 1 Kq
theorem rzQ:rxl.d06 576 768 1914774001112060553293568:=
 Page.d06.auto20 1 Kq
theorem rzR:rxl.d06 768 960 1807483412422942736739840:=
 Page.d06.auto20 1 Kq
theorem rzS:rxl.d06 960 1152 1704577872599439978447360:=
 Page.d06.auto20 1 Kq
theorem rzT:rxl.d06 1152 1344 1606154485233611695412736:=
 Page.d06.auto20 1 Kq
theorem rzU:rxl.d06 1344 1536 1511945857967622138056448:=
 Page.d06.auto20 1 Kq
theorem rzV:rxl.d06 1536 1728 1421842159007084273301504:=
 Page.d06.auto20 1 Kq
theorem rzW:rxl.d06 1728 2112 2589375073828382893638144:=
 Page.d06.auto20 2 Kq
end ahk.Geo.ahm.ahl.d32.d5j.dQA.rua.aAv
end
section
namespace ahk.Geo.ahm.ahl.d32.d5j.dQA.rua.aAv
theorem rDn:rxl.d06 2112 2496 2275720401685508566723584:=
 Page.d06.auto20 2 Kq
theorem rDo:rxl.d06 2496 2880 1990756323188368690129920:=
 Page.d06.auto20 2 Kq
theorem rDp:rxl.d06 2880 3264 1733048091940496362762752:=
 Page.d06.auto20 2 Kq
theorem rDq:rxl.d06 3264 3648 1500617651946205569638400:=
 Page.d06.auto20 2 Kq
theorem rDr:rxl.d06 3648 4032 1291957626877011433497600:=
 Page.d06.auto20 2 Kq
theorem rDs:rxl.d06 4032 4608 1594478770680637132416000:=
 Page.d06.auto20 3 Kq
theorem rDt:rxl.d06 4608 5184 1242427034642666414976000:=
 Page.d06.auto20 3 Kq
theorem rDu:rxl.d06 5184 5952 1212331798000290954700800:=
 Page.d06.auto20 4 Kq
theorem rDv:rxl.d06 5952 6912 972331360220952781401600:=
 Page.d06.auto20 5 Kq
theorem rDw:rxl.d06 6912 8256 688430828725229160460800:=
 Page.d06.auto20 7 Kq
theorem rDx:rxl.d06 8256 10401 272810581008490688601600:=
 Page.d06.auto20 12 Kq
theorem rzX:rxm.d06 0 185 2271454929254309587486260:=
 Page.d06.auto20 1 Kq
theorem rzY:rxm.d06 185 370 2152380885120405496497060:=
 Page.d06.auto20 1 Kq
theorem rz5:rxm.d06 370 555 2037966401281106540094940:=
 Page.d06.auto20 1 Kq
theorem rz6:rxm.d06 555 740 1928043480845388496442965:=
 Page.d06.auto20 1 Kq
theorem rz7:rxm.d06 740 925 1822729253998784053832560:=
 Page.d06.auto20 1 Kq
theorem rz8:rxm.d06 925 1110 1721448371539194922350080:=
 Page.d06.auto20 1 Kq
theorem rz9:rxm.d06 1110 1295 1624623866236548818306640:=
 Page.d06.auto20 1 Kq
theorem rAa:rxm.d06 1295 1480 1531728239246480872059840:=
 Page.d06.auto20 1 Kq
theorem rAb:rxm.d06 1480 1665 1442928272693732085364220:=
 Page.d06.auto20 1 Kq
theorem rAc:rxm.d06 1665 1850 1357862734442366913891540:=
 Page.d06.auto20 1 Kq
theorem rzZ:rxm.d06 1850 2035 1276679561626160320105010:=
 Page.d06.auto20 1 Kq
theorem rz0:rxm.d06 2035 2220 1199004886401938676068675:=
 Page.d06.auto20 1 Kq
theorem rz1:rxm.d06 2220 2405 1124971326195444037033200:=
 Page.d06.auto20 1 Kq
theorem rz2:rxm.d06 2405 2590 1054238885879140078642080:=
 Page.d06.auto20 1 Kq
theorem rz3:rxm.d06 2590 2775 986956346242184426357240:=
 Page.d06.auto20 1 Kq
theorem rz4:rxm.d06 2775 2960 922787622726335212675975:=
 Page.d06.auto20 1 Kq
theorem rAd:rxm.d06 2960 3145 861845015656665474489620:=
 Page.d06.auto20 1 Kq
theorem rAe:rxm.d06 3145 3330 803789321390640187253280:=
 Page.d06.auto20 1 Kq
theorem rDy:rxm.d06 3330 3515 748780675148380939512480:=
 Page.d06.auto20 1 Kq
theorem rDz:rxm.d06 3515 3700 696515294170351146252240:=
 Page.d06.auto20 1 Kq
theorem rDA:rxm.d06 3700 3885 647045699274888825484800:=
 Page.d06.auto20 1 Kq
theorem rDB:rxm.d06 3885 4070 600141664173597513828480:=
 Page.d06.auto20 1 Kq
theorem rDC:rxm.d06 4070 4255 555843880287652849596000:=
 Page.d06.auto20 1 Kq
theorem rDD:rxm.d06 4255 4440 513905858181853172913600:=
 Page.d06.auto20 1 Kq
theorem rDE:rxm.d06 4440 4625 474476151772285943748480:=
 Page.d06.auto20 1 Kq
theorem rDF:rxm.d06 4625 4810 437167043929876427091360:=
 Page.d06.auto20 1 Kq
theorem rDG:rxm.d06 4810 4995 402161494214153859607440:=
 Page.d06.auto20 1 Kq
theorem rDH:rxm.d06 4995 5180 369185536988253218154960:=
 Page.d06.auto20 1 Kq
theorem rDI:rxm.d06 5180 5365 338306410705312260319680:=
 Page.d06.auto20 1 Kq
theorem rDJ:rxm.d06 5365 5735 591506082299529917805600:=
 Page.d06.auto20 2 Kq
theorem rDK:rxm.d06 5735 6105 490101415899755309374320:=
 Page.d06.auto20 2 Kq
theorem rDL:rxm.d06 6105 6475 402003734894813132272080:=
 Page.d06.auto20 2 Kq
theorem rDM:rxm.d06 6475 6845 326116228405222782811440:=
 Page.d06.auto20 2 Kq
theorem rDN:rxm.d06 6845 7400 370724400420711712086240:=
 Page.d06.auto20 3 Kq
theorem rDO:rxm.d06 7400 8140 322790888339214801748560:=
 Page.d06.auto20 4 Kq
theorem rDP:rxm.d06 8140 9065 214877594923812988600320:=
 Page.d06.auto20 5 Kq
theorem rDQ:rxm.d06 9065 10401 83895418702042442907840:=
 Page.d06.auto20 8 Kq
theorem rAf:rxn.d06 0 129 1566536418858135856473546:=
 Page.d06.auto20 1 Kq
theorem rAg:rxn.d06 129 258 1507607327112333953547300:=
 Page.d06.auto20 1 Kq
theorem rAr:rxn.d06 258 387 1450445884454652772140360:=
 Page.d06.auto20 1 Kq
theorem rAC:rxn.d06 387 516 1394705513947888668114432:=
 Page.d06.auto20 1 Kq
end ahk.Geo.ahm.ahl.d32.d5j.dQA.rua.aAv
end
section
namespace ahk.Geo.ahm.ahl.d32.d5j.dQA.rua.aAv
theorem rAF:rxn.d06 516 645 1340752498897811886975114:=
 Page.d06.auto20 1 Kq
theorem rAG:rxn.d06 645 774 1288236550559970103208280:=
 Page.d06.auto20 1 Kq
theorem rAH:rxn.d06 774 903 1237379821960353085597824:=
 Page.d06.auto20 1 Kq
theorem rAI:rxn.d06 903 1032 1187850169502726742260928:=
 Page.d06.auto20 1 Kq
theorem rAJ:rxn.d06 1032 1161 1139952978496591987281948:=
 Page.d06.auto20 1 Kq
theorem rAK:rxn.d06 1161 1290 1093435999422165175918374:=
 Page.d06.auto20 1 Kq
theorem rAh:rxn.d06 1290 1419 1048370454757765355522631:=
 Page.d06.auto20 1 Kq
theorem rAi:rxn.d06 1419 1548 1004623615618155878114922:=
 Page.d06.auto20 1 Kq
theorem rAj:rxn.d06 1548 1677 962365208111182521229296:=
 Page.d06.auto20 1 Kq
theorem rAk:rxn.d06 1677 1806 921269025332528029354839:=
 Page.d06.auto20 1 Kq
theorem rAl:rxn.d06 1806 1935 881648293534480080738165:=
 Page.d06.auto20 1 Kq
theorem rAm:rxn.d06 1935 2064 843170687828092016392884:=
 Page.d06.auto20 1 Kq
theorem rAn:rxn.d06 2064 2193 806063648660574653100282:=
 Page.d06.auto20 1 Kq
theorem rAo:rxn.d06 2193 2322 770097737487516076016991:=
 Page.d06.auto20 1 Kq
theorem rAp:rxn.d06 2322 2451 735394586831031243371736:=
 Page.d06.auto20 1 Kq
theorem rAq:rxn.d06 2451 2580 701775869966335998941904:=
 Page.d06.auto20 1 Kq
theorem rAs:rxn.d06 2580 2709 669374048429975767006464:=
 Page.d06.auto20 1 Kq
theorem rAt:rxn.d06 2709 2838 638056533251614911987972:=
 Page.d06.auto20 1 Kq
theorem rAu:rxn.d06 2838 2967 607883680224052799470308:=
 Page.d06.auto20 1 Kq
theorem rAv:rxn.d06 2967 3096 578694508530081737439246:=
 Page.d06.auto20 1 Kq
theorem rAw:rxn.d06 3096 3225 550649737812530184547344:=
 Page.d06.auto20 1 Kq
theorem rAx:rxn.d06 3225 3354 523548574279814049848562:=
 Page.d06.auto20 1 Kq
theorem rAy:rxn.d06 3354 3483 497483132657362633537377:=
 Page.d06.auto20 1 Kq
theorem rAz:rxn.d06 3483 3612 472351055641815787475502:=
 Page.d06.auto20 1 Kq
theorem rAA:rxn.d06 3612 3741 448223667289609316924742:=
 Page.d06.auto20 1 Kq
theorem rAB:rxn.d06 3741 3870 424941622037165434382034:=
 Page.d06.auto20 1 Kq
theorem rAD:rxn.d06 3870 3999 402650199934614002448573:=
 Page.d06.auto20 1 Kq
theorem rAE:rxn.d06 3999 4128 381158965372088781795246:=
 Page.d06.auto20 1 Kq
theorem rDR:rxn.d06 4128 4257 360582630609489496975656:=
 Page.d06.auto20 1 Kq
theorem rDS:rxn.d06 4257 4386 340787761037876862475398:=
 Page.d06.auto20 1 Kq
theorem rDT:rxn.d06 4386 4515 321848620234511136723507:=
 Page.d06.auto20 1 Kq
theorem rDU:rxn.d06 4515 4644 303652501314070706254824:=
 Page.d06.auto20 1 Kq
theorem rDV:rxn.d06 4644 4773 286267622977529730912948:=
 Page.d06.auto20 1 Kq
theorem rDW:rxn.d06 4773 4902 269592397185673637040438:=
 Page.d06.auto20 1 Kq
theorem rDX:rxn.d06 4902 5031 253681357839284073891561:=
 Page.d06.auto20 1 Kq
theorem rDY:rxn.d06 5031 5160 238445351772622633065108:=
 Page.d06.auto20 1 Kq
theorem rDZ:rxn.d06 5160 5289 223921038242899175318466:=
 Page.d06.auto20 1 Kq
theorem rD0:rxn.d06 5289 5418 210015887816693188003671:=
 Page.d06.auto20 1 Kq
theorem rD1:rxn.d06 5418 5547 196799110834262293799223:=
 Page.d06.auto20 1 Kq
theorem rD2:rxn.d06 5547 5676 184168598479104136748406:=
 Page.d06.auto20 1 Kq
theorem rD3:rxn.d06 5676 5805 172170008090104709907816:=
 Page.d06.auto20 1 Kq
theorem rD4:rxn.d06 5805 5934 160736122061825314577250:=
 Page.d06.auto20 1 Kq
theorem rD5:rxn.d06 5934 6063 149892122898805621355592:=
 Page.d06.auto20 1 Kq
theorem rD6:rxn.d06 6063 6192 139581648989702669025702:=
 Page.d06.auto20 1 Kq
theorem rD7:rxn.d06 6192 6321 129812385617256746726424:=
 Page.d06.auto20 1 Kq
theorem rD8:rxn.d06 6321 6450 120535322728761258343935:=
 Page.d06.auto20 1 Kq
theorem rD9:rxn.d06 6450 6708 215255302818764262358650:=
 Page.d06.auto20 2 Kq
theorem rEa:rxn.d06 6708 6966 183916893113159510682210:=
 Page.d06.auto20 2 Kq
theorem rEb:rxn.d06 6966 7224 156072025505475711990381:=
 Page.d06.auto20 2 Kq
end ahk.Geo.ahm.ahl.d32.d5j.dQA.rua.aAv
end
end
