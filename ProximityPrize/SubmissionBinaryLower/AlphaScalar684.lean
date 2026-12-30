import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ubQ
lemma uBTZ (o g a h yy m k Q loss R T f j pa e zz e2 Z d zd:ℤ)(h0:(a>=0))(h1:(h>=0))(h2:((a+h)=((2*o)+yy)))(h3:(f=(o+(2*g))))(h4:(m>=0))(h5:(j=((m+1)/2)))(h6:(k>=((2*j)-0)))(h7:(loss<=((max 0 ((2*m)-f))+0)))(h8:((yy=0)\/(yy=1)))(h9:((zz=0)\/(zz=1)))(h10:(zd>=0))(h11:(o=((2*e2)+zz)))(h12:(Q=(e2+(2*e))))(h13:(pa=(((max 0 (f-j-a))+1)/2)))(h14:((j>(f-m))->((f-m-0-a)=(2*R))))(h15:((a+(2*R))>=((min j (f-m))-0)))(h16:(Q>=((o+g)-a-R-pa)))(h17:(g=e))(h18:(d=(max a (max ((4*m)-1) (((2*m)+a)-h)))))(h19:((4*T)>=(-(d+1))))(h20:((Z>0)->((Z<=(max (-(zd+R)) (-(e+T))))/\((4*Z)<=(max (d-(4*zd)) (-(zz+(4*T))))))))
  :(((3*loss)+(18*Z))<=((18*k)+(4*a)+(6*e2)+0)):=by
 by_cases c:(j>(f-m))
 .have n:=h14 c
  clear h14
  by_cases q:(Z>0)
  .obtain ⟨premise1_0,premise1_1⟩:=h20 q
   clear h20
   by_cases aw:(0<=((2*m)-f))
   .rw[max_eq_right aw] at h7
    by_cases t:(0<=(f-j-a))
    .rw[max_eq_right t] at h13
     by_cases ax:(j<=(f-m))
     .rw[min_eq_left ax] at h15
      clear*-ax c
      lia
     .rw[min_eq_right (le_of_not_ge ax)] at h15
      by_cases ay:(((4*m)-1)<=(((2*m)+a)-h))
      .rw[max_eq_right ay] at h18
       clear*-ay t c h1 h0
       lia
      .rw[max_eq_left (le_of_not_ge ay)] at h18
       by_cases az:(a<=((4*m)-1))
       .rw[max_eq_right az] at h18
        by_cases ba:((-(zd+R))<=(-(e+T)))
        .rw[max_eq_right ba] at premise1_0
         clear*-t premise1_0 n h19 h18 h17 h16 h13 h12 h7 h6 h5 h3 h0
         lia
        .rw[max_eq_left (le_of_not_ge ba)] at premise1_0
         clear*-t premise1_0 q h17 h16 h15 h13 h12 h10 h8 h7 h6 h5 h3 h2 h1 h0
         lia
       .rw[max_eq_left (le_of_not_ge az)] at h18
        clear*-az t c h0
        lia
    .rw[max_eq_left (le_of_not_ge t)] at h13
     by_cases aA:(j<=(f-m))
     .rw[min_eq_left aA] at h15
      clear*-aA c
      lia
     .rw[min_eq_right (le_of_not_ge aA)] at h15
      by_cases ab:(((4*m)-1)<=(((2*m)+a)-h))
      .rw[max_eq_right ab] at h18
       by_cases ac:(a<=(((2*m)+a)-h))
       .rw[max_eq_right ac] at h18
        by_cases ad:((-(zd+R))<=(-(e+T)))
        .rw[max_eq_right ad] at premise1_0
         by_cases aB:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aB] at premise1_1
          clear*-premise1_1 q n c h19 h18 h17 h16 h13 h12 h11 h9 h8 h7 h6 h5 h3 h2 h1
          lia
         .rw[max_eq_left (le_of_not_ge aB)] at premise1_1
          clear*-ad premise1_1 q n c h19 h18 h17 h16 h13 h12 h10 h7 h6 h5 h3 h1 h0
          lia
        .rw[max_eq_left (le_of_not_ge ad)] at premise1_0
         by_cases aC:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aC] at premise1_1
          clear*-premise1_1 q n c h19 h18 h17 h16 h13 h12 h11 h9 h8 h7 h6 h5 h3 h2 h1
          lia
         .rw[max_eq_left (le_of_not_ge aC)] at premise1_1
          clear*-premise1_1 q n c h18 h17 h16 h13 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
          lia
       .rw[max_eq_left (le_of_not_ge ac)] at h18
        clear*-ac n c h17 h16 h13 h12 h11 h9 h8 h5 h3 h2
        lia
      .rw[max_eq_left (le_of_not_ge ab)] at h18
       by_cases ae:(a<=((4*m)-1))
       .rw[max_eq_right ae] at h18
        by_cases aD:((-(zd+R))<=(-(e+T)))
        .rw[max_eq_right aD] at premise1_0
         clear*-t premise1_0 n h19 h18 h17 h16 h13 h12 h11 h9 h8 h7 h6 h5 h3 h2 h1
         lia
        .rw[max_eq_left (le_of_not_ge aD)] at premise1_0
         clear*-ab premise1_0 q h17 h16 h15 h13 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
         lia
       .rw[max_eq_left (le_of_not_ge ae)] at h18
        clear*-ae ab n c h17 h16 h13 h12 h11 h9 h8 h5 h3 h2
        lia
   .rw[max_eq_left (le_of_not_ge aw)] at h7
    clear*-aw c h5 h4
    lia
  .clear h20
   by_cases af:(0<=((2*m)-f))
   .rw[max_eq_right af] at h7
    by_cases ag:(0<=(f-j-a))
    .rw[max_eq_right ag] at h13
     clear*-ag q n c h17 h16 h13 h12 h8 h7 h6 h5 h3 h2 h1 h0
     lia
    .rw[max_eq_left (le_of_not_ge ag)] at h13
     clear*-q n h17 h16 h13 h12 h11 h9 h8 h7 h6 h5 h4 h3 h2 h1 h0
     lia
   .rw[max_eq_left (le_of_not_ge af)] at h7
    clear*-af c h5 h4
    lia
 .clear h14
  by_cases b:(Z>0)
  .obtain ⟨premise18_0,premise18_1⟩:=h20 b
   clear h20
   by_cases i:(0<=((2*m)-f))
   .rw[max_eq_right i] at h7
    by_cases l:(0<=(f-j-a))
    .rw[max_eq_right l] at h13
     by_cases ah:(j<=(f-m))
     .rw[min_eq_left ah] at h15
      by_cases v:(((4*m)-1)<=(((2*m)+a)-h))
      .rw[max_eq_right v] at h18
       by_cases ai:(a<=(((2*m)+a)-h))
       .rw[max_eq_right ai] at h18
        by_cases aE:((-(zd+R))<=(-(e+T)))
        .rw[max_eq_right aE] at premise18_0
         clear*-v l i premise18_0 b h19 h18 h17 h8 h5 h3 h2 h1
         lia
        .rw[max_eq_left (le_of_not_ge aE)] at premise18_0
         clear*-l i premise18_0 b h17 h16 h15 h13 h12 h10 h8 h7 h6 h5 h3 h2 h1
         lia
       .rw[max_eq_left (le_of_not_ge ai)] at h18
        by_cases aF:((-(zd+R))<=(-(e+T)))
        .rw[max_eq_right aF] at premise18_0
         clear*-v l i premise18_0 b h19 h18 h17 h8 h5 h4 h3 h2
         lia
        .rw[max_eq_left (le_of_not_ge aF)] at premise18_0
         clear*-ai v l i premise18_0 b h15 h10 h5
         lia
      .rw[max_eq_left (le_of_not_ge v)] at h18
       by_cases z:(a<=((4*m)-1))
       .rw[max_eq_right z] at h18
        by_cases aG:((-(zd+R))<=(-(e+T)))
        .rw[max_eq_right aG] at premise18_0
         by_cases aH:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aH] at premise18_1
          clear*-premise18_1 premise18_0 c h19 h18 h17 h11 h7 h6 h5 h4 h3 h0
          lia
         .rw[max_eq_left (le_of_not_ge aH)] at premise18_1
          clear*-premise18_1 premise18_0 b c h19 h18 h17 h11 h10 h9 h7 h6 h5 h3 h0
          lia
        .rw[max_eq_left (le_of_not_ge aG)] at premise18_0
         clear*-v l i premise18_0 b h17 h16 h15 h13 h12 h10 h8 h7 h6 h5 h3 h2
         lia
       .rw[max_eq_left (le_of_not_ge z)] at h18
        by_cases aI:((-(zd+R))<=(-(e+T)))
        .rw[max_eq_right aI] at premise18_0
         by_cases aJ:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aJ] at premise18_1
          clear*-z l i premise18_1 b h19 h18 h9 h5
          lia
         .rw[max_eq_left (le_of_not_ge aJ)] at premise18_1
          clear*-z l i premise18_1 b h18 h10 h5
          lia
        .rw[max_eq_left (le_of_not_ge aI)] at premise18_0
         clear*-z l i premise18_0 b h15 h10 h5
         lia
     .rw[min_eq_right (le_of_not_ge ah)] at h15
      clear*-ah c
      lia
    .rw[max_eq_left (le_of_not_ge l)] at h13
     by_cases aj:(j<=(f-m))
     .rw[min_eq_left aj] at h15
      by_cases r:(((4*m)-1)<=(((2*m)+a)-h))
      .rw[max_eq_right r] at h18
       by_cases w:(a<=(((2*m)+a)-h))
       .rw[max_eq_right w] at h18
        by_cases ak:((-(zd+R))<=(-(e+T)))
        .rw[max_eq_right ak] at premise18_0
         by_cases aK:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aK] at premise18_1
          clear*-premise18_1 b c h19 h18 h11 h9 h8 h7 h6 h5 h4 h2 h1
          lia
         .rw[max_eq_left (le_of_not_ge aK)] at premise18_1
          clear*-premise18_1 b c h18 h11 h10 h9 h8 h7 h6 h5 h4 h2 h1
          lia
        .rw[max_eq_left (le_of_not_ge ak)] at premise18_0
         by_cases al:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right al] at premise18_1
          clear*-al ak i premise18_1 premise18_0 h18 h17 h15 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
          lia
         .rw[max_eq_left (le_of_not_ge al)] at premise18_1
          clear*-premise18_1 b c h18 h11 h10 h9 h8 h7 h6 h5 h4 h2 h1
          lia
       .rw[max_eq_left (le_of_not_ge w)] at h18
        by_cases am:((-(zd+R))<=(-(e+T)))
        .rw[max_eq_right am] at premise18_0
         by_cases aL:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aL] at premise18_1
          clear*-w premise18_1 b c h19 h18 h11 h9 h8 h7 h6 h5 h4 h2
          lia
         .rw[max_eq_left (le_of_not_ge aL)] at premise18_1
          clear*-w premise18_1 b c h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
          lia
        .rw[max_eq_left (le_of_not_ge am)] at premise18_0
         by_cases an:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right an] at premise18_1
          clear*-an am w r i premise18_1 h18 h17 h15 h11 h10 h9 h8 h7 h6 h5 h3 h2
          lia
         .rw[max_eq_left (le_of_not_ge an)] at premise18_1
          clear*-w premise18_1 b c h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
          lia
      .rw[max_eq_left (le_of_not_ge r)] at h18
       by_cases ao:(a<=((4*m)-1))
       .rw[max_eq_right ao] at h18
        by_cases aM:((-(zd+R))<=(-(e+T)))
        .rw[max_eq_right aM] at premise18_0
         by_cases aN:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aN] at premise18_1
          clear*-premise18_1 premise18_0 c h19 h18 h17 h11 h7 h6 h5 h4 h3 h0
          lia
         .rw[max_eq_left (le_of_not_ge aN)] at premise18_1
          clear*-l premise18_1 premise18_0 b c h19 h18 h17 h11 h10 h9 h7 h6 h5 h3
          lia
        .rw[max_eq_left (le_of_not_ge aM)] at premise18_0
         clear*-ao r premise18_0 b h17 h16 h15 h13 h12 h10 h8 h7 h6 h5 h3 h2
         lia
       .rw[max_eq_left (le_of_not_ge ao)] at h18
        by_cases aO:((-(zd+R))<=(-(e+T)))
        .rw[max_eq_right aO] at premise18_0
         by_cases aP:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aP] at premise18_1
          clear*-r premise18_1 b c h19 h18 h11 h9 h8 h7 h6 h5 h4 h2
          lia
         .rw[max_eq_left (le_of_not_ge aP)] at premise18_1
          clear*-r premise18_1 b c h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
          lia
        .rw[max_eq_left (le_of_not_ge aO)] at premise18_0
         clear*-r premise18_0 b h17 h16 h15 h13 h12 h10 h8 h7 h6 h5 h4 h3 h2
         lia
     .rw[min_eq_right (le_of_not_ge aj)] at h15
      clear*-aj c
      lia
   .rw[max_eq_left (le_of_not_ge i)] at h7
    by_cases p:(0<=(f-j-a))
    .rw[max_eq_right p] at h13
     by_cases ap:(j<=(f-m))
     .rw[min_eq_left ap] at h15
      by_cases x:(((4*m)-1)<=(((2*m)+a)-h))
      .rw[max_eq_right x] at h18
       by_cases aa:(a<=(((2*m)+a)-h))
       .rw[max_eq_right aa] at h18
        by_cases aQ:((-(zd+R))<=(-(e+T)))
        .rw[max_eq_right aQ] at premise18_0
         clear*-p i premise18_0 b h19 h18 h17 h11 h9 h8 h7 h6 h5 h3 h2 h1
         lia
        .rw[max_eq_left (le_of_not_ge aQ)] at premise18_0
         by_cases aR:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aR] at premise18_1
          clear*-premise18_1 b h19 h18 h11 h9 h8 h7 h6 h5 h4 h2 h1
          lia
         .rw[max_eq_left (le_of_not_ge aR)] at premise18_1
          clear*-premise18_1 b h18 h11 h10 h9 h8 h7 h6 h5 h4 h2 h1
          lia
       .rw[max_eq_left (le_of_not_ge aa)] at h18
        by_cases aS:((-(zd+R))<=(-(e+T)))
        .rw[max_eq_right aS] at premise18_0
         clear*-x p premise18_0 b h19 h18 h17 h11 h9 h8 h7 h6 h5 h4 h3 h2
         lia
        .rw[max_eq_left (le_of_not_ge aS)] at premise18_0
         by_cases aT:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aT] at premise18_1
          clear*-aa premise18_1 b h19 h18 h11 h9 h8 h7 h6 h5 h4 h2
          lia
         .rw[max_eq_left (le_of_not_ge aT)] at premise18_1
          clear*-aa premise18_1 b h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
          lia
      .rw[max_eq_left (le_of_not_ge x)] at h18
       by_cases aq:(a<=((4*m)-1))
       .rw[max_eq_right aq] at h18
        by_cases aU:((-(zd+R))<=(-(e+T)))
        .rw[max_eq_right aU] at premise18_0
         by_cases aV:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aV] at premise18_1
          clear*-premise18_1 premise18_0 c h19 h18 h17 h11 h7 h6 h5 h4 h3 h0
          lia
         .rw[max_eq_left (le_of_not_ge aV)] at premise18_1
          clear*-i premise18_1 premise18_0 b h19 h18 h17 h11 h10 h9 h7 h6 h5 h3 h0
          lia
        .rw[max_eq_left (le_of_not_ge aU)] at premise18_0
         clear*-aq x premise18_0 b h15 h11 h10 h9 h8 h7 h6 h5 h2
         lia
       .rw[max_eq_left (le_of_not_ge aq)] at h18
        by_cases aW:((-(zd+R))<=(-(e+T)))
        .rw[max_eq_right aW] at premise18_0
         by_cases aX:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aX] at premise18_1
          clear*-p premise18_1 premise18_0 b h19 h18 h17 h11 h9 h7 h6 h5 h4 h3
          lia
         .rw[max_eq_left (le_of_not_ge aX)] at premise18_1
          clear*-p premise18_1 premise18_0 b h19 h18 h17 h11 h10 h9 h7 h6 h5 h4 h3
          lia
        .rw[max_eq_left (le_of_not_ge aW)] at premise18_0
         by_cases aY:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aY] at premise18_1
          clear*-x premise18_1 b h19 h18 h11 h9 h8 h7 h6 h5 h4 h2
          lia
         .rw[max_eq_left (le_of_not_ge aY)] at premise18_1
          clear*-x premise18_1 b h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
          lia
     .rw[min_eq_right (le_of_not_ge ap)] at h15
      clear*-ap c
      lia
    .rw[max_eq_left (le_of_not_ge p)] at h13
     by_cases ar:(j<=(f-m))
     .rw[min_eq_left ar] at h15
      by_cases s:(((4*m)-1)<=(((2*m)+a)-h))
      .rw[max_eq_right s] at h18
       by_cases y:(a<=(((2*m)+a)-h))
       .rw[max_eq_right y] at h18
        by_cases aZ:((-(zd+R))<=(-(e+T)))
        .rw[max_eq_right aZ] at premise18_0
         by_cases a0:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right a0] at premise18_1
          clear*-premise18_1 b h19 h18 h11 h9 h8 h7 h6 h5 h4 h2 h1
          lia
         .rw[max_eq_left (le_of_not_ge a0)] at premise18_1
          clear*-premise18_1 b h18 h11 h10 h9 h8 h7 h6 h5 h4 h2 h1
          lia
        .rw[max_eq_left (le_of_not_ge aZ)] at premise18_0
         by_cases a1:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right a1] at premise18_1
          clear*-premise18_1 b h19 h18 h11 h9 h8 h7 h6 h5 h4 h2 h1
          lia
         .rw[max_eq_left (le_of_not_ge a1)] at premise18_1
          clear*-premise18_1 b h18 h11 h10 h9 h8 h7 h6 h5 h4 h2 h1
          lia
       .rw[max_eq_left (le_of_not_ge y)] at h18
        by_cases a2:((-(zd+R))<=(-(e+T)))
        .rw[max_eq_right a2] at premise18_0
         by_cases a3:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right a3] at premise18_1
          clear*-y premise18_1 b h19 h18 h11 h9 h8 h7 h6 h5 h4 h2
          lia
         .rw[max_eq_left (le_of_not_ge a3)] at premise18_1
          clear*-y premise18_1 b h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
          lia
        .rw[max_eq_left (le_of_not_ge a2)] at premise18_0
         by_cases a4:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right a4] at premise18_1
          clear*-y premise18_1 b h19 h18 h11 h9 h8 h7 h6 h5 h4 h2
          lia
         .rw[max_eq_left (le_of_not_ge a4)] at premise18_1
          clear*-y premise18_1 b h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
          lia
      .rw[max_eq_left (le_of_not_ge s)] at h18
       by_cases au:(a<=((4*m)-1))
       .rw[max_eq_right au] at h18
        by_cases a5:((-(zd+R))<=(-(e+T)))
        .rw[max_eq_right a5] at premise18_0
         by_cases a6:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right a6] at premise18_1
          clear*-premise18_1 premise18_0 c h19 h18 h17 h11 h7 h6 h5 h4 h3 h0
          lia
         .rw[max_eq_left (le_of_not_ge a6)] at premise18_1
          clear*-p i premise18_1 premise18_0 b h19 h18 h17 h11 h10 h9 h7 h6 h5 h3
          lia
        .rw[max_eq_left (le_of_not_ge a5)] at premise18_0
         clear*-au s p i premise18_0 h15 h11 h10 h9 h8 h7 h6 h5 h2
         lia
       .rw[max_eq_left (le_of_not_ge au)] at h18
        by_cases av:((-(zd+R))<=(-(e+T)))
        .rw[max_eq_right av] at premise18_0
         by_cases a7:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right a7] at premise18_1
          clear*-s premise18_1 b h19 h18 h11 h9 h8 h7 h6 h5 h4 h2
          lia
         .rw[max_eq_left (le_of_not_ge a7)] at premise18_1
          clear*-s premise18_1 b h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
          lia
        .rw[max_eq_left (le_of_not_ge av)] at premise18_0
         by_cases a8:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right a8] at premise18_1
          clear*-av s p premise18_1 h19 h18 h17 h16 h13 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2 h0
          lia
         .rw[max_eq_left (le_of_not_ge a8)] at premise18_1
          clear*-s premise18_1 b h18 h11 h10 h9 h8 h7 h6 h5 h4 h2
          lia
     .rw[min_eq_right (le_of_not_ge ar)] at h15
      clear*-ar c
      lia
  .clear h20
   by_cases a9:(0<=((2*m)-f))
   .rw[max_eq_right a9] at h7
    clear*-b c h11 h9 h8 h7 h6 h5 h4 h2 h1 h0
    lia
   .rw[max_eq_left (le_of_not_ge a9)] at h7
    clear*-b h11 h9 h8 h7 h6 h5 h4 h2 h1 h0
    lia
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
section
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ubQ
lemma uBTX (o g a h yy m k Q loss R T e i pa f zz y Z d zd:ℤ)(h0:(a>=0))(h1:(h>=0))(h2:((a+h)=((2*o)+yy)))(h3:(e=(o+(2*g))))(h4:(m>=0))(h5:(i=((m+1)/2)))(h6:(k>=((2*i)-0)))(h7:(loss<=((max 0 ((2*m)-e))+0)))(h8:((zz=0)\/(zz=1)))(h9:(zd>=0))(h10:(o=((2*y)+zz)))(h11:(Q=(y+(2*f))))(h12:(pa=(((max 0 (e-i-a))+1)/2)))(h13:((i>(e-m))->((e-m-0-a)=(2*R))))(h14:((a+(2*R))>=((min i (e-m))-0)))(h15:(Q>=((o+g)-a-R-pa)))(h16:(g=f))(h17:(yy=zz))(h18:(d=(max a (max (4*m) (((2*m)+a)-h)))))(h19:((4*T)>=(-(d+1))))(h20:((Z>0)->((Z<=(max (-(zd+R)) (-(f+T))))/\((4*Z)<=(max (d-(4*zd)) (-(zz+(4*T))))))))
  :(((3*loss)+(18*Z))<=((18*k)+(4*a)+(6*y)+0)):=by
 by_cases c:(i>(e-m))
 .have l:=h13 c
  clear h13
  by_cases s:(Z>0)
  .obtain ⟨premise1_0,premise1_1⟩:=h20 s
   clear h20
   by_cases av:(0<=((2*m)-e))
   .rw[max_eq_right av] at h7
    by_cases w:(0<=(e-i-a))
    .rw[max_eq_right w] at h12
     by_cases aw:(i<=(e-m))
     .rw[min_eq_left aw] at h14
      clear*-aw c
      lia
     .rw[min_eq_right (le_of_not_ge aw)] at h14
      by_cases ax:((4*m)<=(((2*m)+a)-h))
      .rw[max_eq_right ax] at h18
       clear*-ax w c h1 h0
       lia
      .rw[max_eq_left (le_of_not_ge ax)] at h18
       by_cases ay:(a<=(4*m))
       .rw[max_eq_right ay] at h18
        by_cases a9:((-(zd+R))<=(-(f+T)))
        .rw[max_eq_right a9] at premise1_0
         clear*-premise1_0 l h19 h18 h17 h16 h15 h12 h11 h10 h8 h7 h6 h5 h3 h2 h1 h0
         have tB: -m<= T:=by
          clear*-h18 h19
          lia
         have qB:m+i-1<=2*y+6*g:=by
          clear*-l h15 h12 h11 h16 h3
          lia
         by_cases e0:y=0
         .by_cases z0:zz=0
          .have am:a=0:=by
            clear*-h10 h2 h1 h0 h17 e0 z0
            lia
           have mE:m=2*(g-R):=by
            clear*-l h3 h10 e0 z0 am
            lia
           have cB:m+i<=6*g:=by
            clear*-mE h5 qB e0
            lia
           lia
          .by_cases am:a=0
           .have ba:m%2=1:=by
             clear*-l h3 h10 h8 e0 z0 am h17 h2 h0 h1
             lia
            lia
           .lia
         .lia
        .rw[max_eq_left (le_of_not_ge a9)] at premise1_0
         clear*-w premise1_0 s h17 h14 h10 h9 h8 h7 h6 h5 h2 h1 h0
         lia
       .rw[max_eq_left (le_of_not_ge ay)] at h18
        clear*-ay w c h0
        lia
    .rw[max_eq_left (le_of_not_ge w)] at h12
     by_cases az:(i<=(e-m))
     .rw[min_eq_left az] at h14
      clear*-az c
      lia
     .rw[min_eq_right (le_of_not_ge az)] at h14
      by_cases ad:((4*m)<=(((2*m)+a)-h))
      .rw[max_eq_right ad] at h18
       by_cases ae:(a<=(((2*m)+a)-h))
       .rw[max_eq_right ae] at h18
        by_cases af:((-(zd+R))<=(-(f+T)))
        .rw[max_eq_right af] at premise1_0
         by_cases aA:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aA] at premise1_1
          clear*-premise1_1 premise1_0 l c h19 h18 h17 h16 h15 h12 h11 h10 h7 h6 h5 h3 h2 h1
          lia
         .rw[max_eq_left (le_of_not_ge aA)] at premise1_1
          clear*-af premise1_1 premise1_0 l c h19 h18 h17 h16 h15 h12 h11 h10 h7 h6 h5 h3 h2 h1
          lia
        .rw[max_eq_left (le_of_not_ge af)] at premise1_0
         by_cases aB:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aB] at premise1_1
          clear*-premise1_1 premise1_0 s l c h19 h18 h17 h16 h15 h12 h11 h10 h9 h7 h6 h5 h3 h2 h1
          lia
         .rw[max_eq_left (le_of_not_ge aB)] at premise1_1
          clear*-premise1_1 s l c h18 h17 h16 h15 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
          lia
       .rw[max_eq_left (le_of_not_ge ae)] at h18
        clear*-ae l c h17 h16 h15 h12 h11 h10 h5 h3 h2
        lia
      .rw[max_eq_left (le_of_not_ge ad)] at h18
       by_cases ag:(a<=(4*m))
       .rw[max_eq_right ag] at h18
        by_cases aC:((-(zd+R))<=(-(f+T)))
        .rw[max_eq_right aC] at premise1_0
         clear*-w premise1_0 l h19 h18 h17 h16 h15 h12 h11 h10 h7 h6 h5 h3 h2 h1
         lia
        .rw[max_eq_left (le_of_not_ge aC)] at premise1_0
         clear*-ad premise1_0 s h17 h16 h15 h14 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2 h1
         lia
       .rw[max_eq_left (le_of_not_ge ag)] at h18
        clear*-ag ad l c h17 h16 h15 h12 h11 h10 h5 h3 h2
        lia
   .rw[max_eq_left (le_of_not_ge av)] at h7
    clear*-av c h5 h4
    lia
  .clear h20
   by_cases ah:(0<=((2*m)-e))
   .rw[max_eq_right ah] at h7
    by_cases z:(0<=(e-i-a))
    .rw[max_eq_right z] at h12
     clear*-z s c h17 h10 h8 h7 h6 h5 h2 h1 h0
     lia
    .rw[max_eq_left (le_of_not_ge z)] at h12
     clear*-z s l c h17 h16 h15 h12 h11 h10 h8 h7 h6 h5 h3 h2 h1
     lia
   .rw[max_eq_left (le_of_not_ge ah)] at h7
    clear*-ah c h5 h4
    lia
 .clear h13
  by_cases b:(Z>0)
  .obtain ⟨premise18_0,premise18_1⟩:=h20 b
   clear h20
   by_cases j:(0<=((2*m)-e))
   .rw[max_eq_right j] at h7
    by_cases n:(0<=(e-i-a))
    .rw[max_eq_right n] at h12
     by_cases ai:(i<=(e-m))
     .rw[min_eq_left ai] at h14
      by_cases aa:((4*m)<=(((2*m)+a)-h))
      .rw[max_eq_right aa] at h18
       by_cases aj:(a<=(((2*m)+a)-h))
       .rw[max_eq_right aj] at h18
        by_cases aD:((-(zd+R))<=(-(f+T)))
        .rw[max_eq_right aD] at premise18_0
         clear*-n premise18_0 b h19 h18 h17 h16 h10 h8 h7 h6 h5 h3 h2 h1 h0
         lia
        .rw[max_eq_left (le_of_not_ge aD)] at premise18_0
         clear*-aa n j premise18_0 b h14 h9 h5 h1
         lia
       .rw[max_eq_left (le_of_not_ge aj)] at h18
        clear*-aj aa n j h5 h4
        lia
      .rw[max_eq_left (le_of_not_ge aa)] at h18
       by_cases ak:(a<=(4*m))
       .rw[max_eq_right ak] at h18
        by_cases aE:((-(zd+R))<=(-(f+T)))
        .rw[max_eq_right aE] at premise18_0
         by_cases aF:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aF] at premise18_1
          clear*-premise18_1 premise18_0 b c h19 h18 h16 h10 h8 h7 h6 h5 h3 h0
          lia
         .rw[max_eq_left (le_of_not_ge aF)] at premise18_1
          clear*-premise18_1 premise18_0 b c h19 h18 h16 h10 h9 h8 h7 h6 h5 h3 h0
          lia
        .rw[max_eq_left (le_of_not_ge aE)] at premise18_0
         clear*-n j premise18_0 b h17 h14 h10 h9 h8 h7 h6 h5 h2 h1
         lia
       .rw[max_eq_left (le_of_not_ge ak)] at h18
        clear*-ak n j h5 h4
        lia
     .rw[min_eq_right (le_of_not_ge ai)] at h14
      clear*-ai c
      lia
    .rw[max_eq_left (le_of_not_ge n)] at h12
     by_cases al:(i<=(e-m))
     .rw[min_eq_left al] at h14
      by_cases t:((4*m)<=(((2*m)+a)-h))
      .rw[max_eq_right t] at h18
       by_cases x:(a<=(((2*m)+a)-h))
       .rw[max_eq_right x] at h18
        by_cases an:((-(zd+R))<=(-(f+T)))
        .rw[max_eq_right an] at premise18_0
         by_cases aG:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aG] at premise18_1
          clear*-premise18_1 b c h19 h18 h17 h10 h8 h7 h6 h5 h4 h2 h1
          lia
         .rw[max_eq_left (le_of_not_ge aG)] at premise18_1
          clear*-premise18_1 b c h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
          lia
        .rw[max_eq_left (le_of_not_ge an)] at premise18_0
         by_cases aH:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aH] at premise18_1
          clear*-an premise18_1 b h19 h18 h17 h16 h15 h14 h12 h11 h10 h9 h7 h6 h5 h4 h3 h2 h1
          lia
         .rw[max_eq_left (le_of_not_ge aH)] at premise18_1
          clear*-premise18_1 b c h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
          lia
       .rw[max_eq_left (le_of_not_ge x)] at h18
        by_cases aI:((-(zd+R))<=(-(f+T)))
        .rw[max_eq_right aI] at premise18_0
         by_cases aJ:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aJ] at premise18_1
          clear*-x premise18_1 b c h19 h18 h17 h10 h8 h7 h6 h5 h4 h2
          lia
         .rw[max_eq_left (le_of_not_ge aJ)] at premise18_1
          clear*-premise18_1 b c h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
          lia
        .rw[max_eq_left (le_of_not_ge aI)] at premise18_0
         by_cases aK:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aK] at premise18_1
          clear*-x premise18_1 premise18_0 b c h19 h18 h17 h16 h15 h12 h11 h10 h9 h7 h6 h5 h4 h3 h2
          lia
         .rw[max_eq_left (le_of_not_ge aK)] at premise18_1
          clear*-x premise18_1 b c h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
          lia
      .rw[max_eq_left (le_of_not_ge t)] at h18
       by_cases ao:(a<=(4*m))
       .rw[max_eq_right ao] at h18
        by_cases aL:((-(zd+R))<=(-(f+T)))
        .rw[max_eq_right aL] at premise18_0
         by_cases aM:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aM] at premise18_1
          clear*-n premise18_1 c h19 h18 h17 h10 h7 h6 h5 h4 h2 h1
          lia
         .rw[max_eq_left (le_of_not_ge aM)] at premise18_1
          clear*-n premise18_1 b c h18 h17 h10 h9 h8 h7 h6 h5 h2 h1
          lia
        .rw[max_eq_left (le_of_not_ge aL)] at premise18_0
         clear*-t j premise18_0 b h17 h16 h15 h14 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2
         lia
       .rw[max_eq_left (le_of_not_ge ao)] at h18
        by_cases aN:((-(zd+R))<=(-(f+T)))
        .rw[max_eq_right aN] at premise18_0
         by_cases aO:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aO] at premise18_1
          clear*-t n premise18_1 c h19 h18 h17 h10 h7 h6 h5 h4 h2
          lia
         .rw[max_eq_left (le_of_not_ge aO)] at premise18_1
          clear*-t premise18_1 b c h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
          lia
        .rw[max_eq_left (le_of_not_ge aN)] at premise18_0
         clear*-ao t j premise18_0 b h17 h16 h15 h12 h11 h10 h9 h8 h7 h6 h5 h3 h2
         lia
     .rw[min_eq_right (le_of_not_ge al)] at h14
      clear*-al c
      lia
   .rw[max_eq_left (le_of_not_ge j)] at h7
    by_cases p:(0<=(e-i-a))
    .rw[max_eq_right p] at h12
     by_cases ap:(i<=(e-m))
     .rw[min_eq_left ap] at h14
      by_cases q:((4*m)<=(((2*m)+a)-h))
      .rw[max_eq_right q] at h18
       by_cases ab:(a<=(((2*m)+a)-h))
       .rw[max_eq_right ab] at h18
        by_cases aP:((-(zd+R))<=(-(f+T)))
        .rw[max_eq_right aP] at premise18_0
         clear*-p j premise18_0 h19 h18 h17 h16 h10 h7 h6 h5 h4 h3 h2 h1
         lia
        .rw[max_eq_left (le_of_not_ge aP)] at premise18_0
         by_cases aQ:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aQ] at premise18_1
          clear*-premise18_1 b h19 h18 h17 h10 h8 h7 h6 h5 h4 h2 h1
          lia
         .rw[max_eq_left (le_of_not_ge aQ)] at premise18_1
          clear*-premise18_1 b h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
          lia
       .rw[max_eq_left (le_of_not_ge ab)] at h18
        by_cases aR:((-(zd+R))<=(-(f+T)))
        .rw[max_eq_right aR] at premise18_0
         clear*-q p premise18_0 b h19 h18 h17 h16 h10 h8 h7 h6 h5 h4 h3 h2
         lia
        .rw[max_eq_left (le_of_not_ge aR)] at premise18_0
         by_cases aS:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aS] at premise18_1
          clear*-ab premise18_1 b h19 h18 h17 h10 h8 h7 h6 h5 h4 h2
          lia
         .rw[max_eq_left (le_of_not_ge aS)] at premise18_1
          clear*-ab premise18_1 b h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
          lia
      .rw[max_eq_left (le_of_not_ge q)] at h18
       by_cases ac:(a<=(4*m))
       .rw[max_eq_right ac] at h18
        by_cases aT:((-(zd+R))<=(-(f+T)))
        .rw[max_eq_right aT] at premise18_0
         by_cases aU:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aU] at premise18_1
          clear*-j premise18_1 premise18_0 b h19 h18 h16 h10 h8 h7 h6 h5 h3 h0
          lia
         .rw[max_eq_left (le_of_not_ge aU)] at premise18_1
          clear*-premise18_1 h18 h17 h10 h9 h8 h7 h6 h5 h2 h1 h0
          lia
        .rw[max_eq_left (le_of_not_ge aT)] at premise18_0
         clear*-ac q premise18_0 b h17 h14 h10 h9 h8 h7 h6 h5 h2
         lia
       .rw[max_eq_left (le_of_not_ge ac)] at h18
        by_cases aV:((-(zd+R))<=(-(f+T)))
        .rw[max_eq_right aV] at premise18_0
         by_cases aW:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aW] at premise18_1
          clear*-ac q premise18_1 h19 h18 h17 h10 h7 h6 h5 h4 h2
          lia
         .rw[max_eq_left (le_of_not_ge aW)] at premise18_1
          clear*-premise18_1 b h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
          lia
        .rw[max_eq_left (le_of_not_ge aV)] at premise18_0
         by_cases aX:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aX] at premise18_1
          clear*-q premise18_1 premise18_0 b h19 h18 h17 h14 h10 h9 h7 h6 h5 h4 h2
          lia
         .rw[max_eq_left (le_of_not_ge aX)] at premise18_1
          clear*-q premise18_1 b h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
          lia
     .rw[min_eq_right (le_of_not_ge ap)] at h14
      clear*-ap c
      lia
    .rw[max_eq_left (le_of_not_ge p)] at h12
     by_cases aq:(i<=(e-m))
     .rw[min_eq_left aq] at h14
      by_cases r:((4*m)<=(((2*m)+a)-h))
      .rw[max_eq_right r] at h18
       by_cases v:(a<=(((2*m)+a)-h))
       .rw[max_eq_right v] at h18
        by_cases aY:((-(zd+R))<=(-(f+T)))
        .rw[max_eq_right aY] at premise18_0
         by_cases aZ:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right aZ] at premise18_1
          clear*-premise18_1 b h19 h18 h17 h10 h8 h7 h6 h5 h4 h2 h1
          lia
         .rw[max_eq_left (le_of_not_ge aZ)] at premise18_1
          clear*-premise18_1 b h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
          lia
        .rw[max_eq_left (le_of_not_ge aY)] at premise18_0
         by_cases a0:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right a0] at premise18_1
          clear*-premise18_1 h19 h18 h17 h10 h7 h6 h5 h4 h2 h1 h0
          lia
         .rw[max_eq_left (le_of_not_ge a0)] at premise18_1
          clear*-premise18_1 b h18 h17 h10 h9 h8 h7 h6 h5 h4 h2 h1
          lia
       .rw[max_eq_left (le_of_not_ge v)] at h18
        by_cases ar:((-(zd+R))<=(-(f+T)))
        .rw[max_eq_right ar] at premise18_0
         by_cases a1:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right a1] at premise18_1
          clear*-v premise18_1 b h19 h18 h17 h10 h8 h7 h6 h5 h4 h2
          lia
         .rw[max_eq_left (le_of_not_ge a1)] at premise18_1
          clear*-v premise18_1 b h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
          lia
        .rw[max_eq_left (le_of_not_ge ar)] at premise18_0
         by_cases a2:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right a2] at premise18_1
          clear*-ar v p premise18_1 b h19 h18 h17 h16 h14 h10 h9 h7 h6 h5 h4 h3 h2
          lia
         .rw[max_eq_left (le_of_not_ge a2)] at premise18_1
          clear*-v premise18_1 b h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
          lia
      .rw[max_eq_left (le_of_not_ge r)] at h18
       by_cases au:(a<=(4*m))
       .rw[max_eq_right au] at h18
        by_cases a3:((-(zd+R))<=(-(f+T)))
        .rw[max_eq_right a3] at premise18_0
         by_cases a4:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right a4] at premise18_1
          clear*-p premise18_1 c h19 h18 h17 h10 h7 h6 h5 h4 h2 h1
          lia
         .rw[max_eq_left (le_of_not_ge a4)] at premise18_1
          clear*-p j premise18_1 premise18_0 b h19 h18 h16 h10 h9 h8 h7 h6 h5 h3
          lia
        .rw[max_eq_left (le_of_not_ge a3)] at premise18_0
         clear*-au r premise18_0 b h17 h14 h10 h9 h8 h7 h6 h5 h2
         lia
       .rw[max_eq_left (le_of_not_ge au)] at h18
        by_cases a5:((-(zd+R))<=(-(f+T)))
        .rw[max_eq_right a5] at premise18_0
         by_cases a6:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right a6] at premise18_1
          clear*-r p j premise18_1 h19 h18 h17 h10 h7 h6 h5 h4 h2
          lia
         .rw[max_eq_left (le_of_not_ge a6)] at premise18_1
          clear*-r premise18_1 b h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
          lia
        .rw[max_eq_left (le_of_not_ge a5)] at premise18_0
         by_cases a7:((d-(4*zd))<=(-(zz+(4*T))))
         .rw[max_eq_right a7] at premise18_1
          clear*-r premise18_1 premise18_0 b h19 h18 h17 h14 h10 h9 h7 h6 h5 h4 h2
          lia
         .rw[max_eq_left (le_of_not_ge a7)] at premise18_1
          clear*-r premise18_1 b h18 h17 h10 h9 h8 h7 h6 h5 h4 h2
          lia
     .rw[min_eq_right (le_of_not_ge aq)] at h14
      clear*-aq c
      lia
  .clear h20
   by_cases a8:(0<=((2*m)-e))
   .rw[max_eq_right a8] at h7
    clear*-b c h17 h10 h8 h7 h6 h5 h4 h2 h1 h0
    lia
   .rw[max_eq_left (le_of_not_ge a8)] at h7
    clear*-b h17 h10 h8 h7 h6 h5 h4 h2 h1 h0
    lia
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
section
section
namespace ProximityPrize.SubmissionBinaryLower.ujB
section
set_option maxHeartbeats 350000
set_option maxRecDepth 4600
private lemma u7z (x h:ℤ)(b:0<=x)(a:0<=h) :
  (max 0 (x-h)+1)/2<=x:=by
 rcases le_total 0 (x-h) with h₁ | h₁
 .rw[max_eq_right h₁];omega
 .rw[max_eq_left h₁];omega
private lemma uCDk (b c k d a p2 g l j C i e f:ℤ)(m : (i=0/\c=0/\a=0)\/(i=0/\c=1/\a=1)\/(i=1/\c=0/\a=1)\/(i=1/\c=1/\a=0))(n : g=0\/g=1)(o : j=0\/j=1)(v : b+p2<=C)(w : b+l<=C)(x : 2*(b+2*p2+g) >= 2*(2*k+c)+(2*d+a)-(2*b+c)-i+2*e)(y : 2*(b+2*l+j) >= 2*(2*k+c)+(2*b+c)+i-(2*d+a)+2*f)(r : 4*(2*k+c)+2*(2*b+c)+a > (b+2*p2+g)+6*C+i+(2*d+a))(ho : -i<=2*b+c)(z : 0<=2*d+a)(hs : 0<2*k+c)(s : 0<=b+2*p2+g)(p : b<=b+2*p2+g)(q : b<=b+2*l+j)(t : 2*d+a<=2*(2*b+c)+1+i)(extra : (e=1/\f=1/\0<2*d+a) \/ (e=0/\f=1/\0<2*d+a/\2*(2*b+c)+i<=2*d+a) \/
           (e=1/\f=0/\2*d+a=0) \/ (e=0/\f=0/\2*d+a=0/\2*(2*b+c)+i<=2*d+a) \/
           (e=0/\f=0/\(2*d+a<=i-c\/2*(2*b+c)+i+c<=2*d+a))) : False:=by
 rcases m with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
 rcases n with rfl|rfl <;> rcases o with rfl|rfl <;>
 rcases extra with ⟨rfl,rfl,_⟩|⟨rfl,rfl,_,_⟩|⟨rfl,rfl,_⟩|⟨rfl,rfl,_,_⟩|⟨rfl,rfl,h|h⟩ <;> lia
lemma uCDj (i o g a h y m k P Q C loss R:ℤ)(p:i=0\/i=1)(ar : -i<=o/\0<=g/\0<=a /\ -i<=h /\
   a+h=2*o+y/\0<=y/\y<=1)(ai:let th:=o+2*g
       0 <= m/\m<=2*th/\2*((m+1)/2)-2*i<=k /\
        loss <= max 0 (2*m-th)+2*i)
  (payers:0<=P/\o/2<=P/\o/2<=Q /\
   o/2+(P-o/2)/2<=C/\o/2+(Q-o/2)/2<=C)
  (oddMin:min P Q<=o/2+2*g)
  (pole:let th:=o+2*g
      let e:=(m+1)/2
      th < m -> th-m-i-a=2*R /\
       g-i-R-(max 0 (th-e-h-i)+1)/2<=P /\
       o+g-a-R-(max 0 (th-e-a)+1)/2<=Q)
  (neg:o = -1 -> a=0 -> k= -2 -> loss=2 -> False)
  (pos:i=0 -> o=1 -> a<=1 -> k=0 -> loss=0 -> False)
  (b:ℤ) (allow:0<= b/\b<= i) (one:b=1 -> o=1 -> k= -2 -> loss=2 -> 2<= a) :
  4*loss+2*o+a%2<=4*k+P+6*C+18*i+a-b:=by
 dsimp only at ai pole;rcases ar with ⟨ho,hg,ha,hh,hah,hy,hy'⟩;rcases ai with ⟨hm,hm',hk,hl⟩;rcases payers with ⟨hp,hp',hq,hcp,hcq⟩
 by_cases j:o+2*g < m
 .let c:=m-(o+2*g)
  let x:=o+2*g-(m+1)/2;let e:=2*((m+1)/2)-m;obtain ⟨hr,hb,hw⟩:=pole j;have hx:0<=x:=by dsimp[x];clear*-hm hm';lia
  have he:e=0\/e=1:=by dsimp[e];clear*-m;lia
  have hB:=u7z x (h+i) hx (by linarith only[hh])
  rw[show x-(h+i)=x-h-i by ring] at hB
  have hA:=u7z x a hx ha;change g-i-R-(max 0 (x-h-i)+1)/2<=P at hb;change o+g-a-R-(max 0 (x-a)+1)/2<=Q at hw;have n:o+2*g=c+2*x+e:=by dsimp[x,c,e];ring
  have t:2*R = -c-i-a:=by dsimp[c];linarith only[hr]
  have v:2*c+a+e-o-i<=2*P:=by linarith only[t,n,hB,hb]
  have w:2*c+o+e+i-a<=2*Q:=by linarith only[t,n,hA,hw]
  have ay:0<=2*m-(o+2*g):=by linarith only[j,hm]
  rw[max_eq_right ay] at hl
  have extra:0<a -> 0<x -> 2*c+o+e+i-a+2<=2*Q:=by
   intro f xp;have aB:(max 0 (x-a)+1)/2<=x-1:=by clear*-f xp;lia
   linarith only[t,n,aB,hw]
  have ah:0<h+i -> 0<x -> 2*c+a+e-o-i+2<=2*P:=by
   intro f xp;have aC:(max 0 (x-h-i)+1)/2<=x-1:=by clear*-f xp;lia
   linarith only[t,n,aC,hb]
  have hs:0<c:=by clear*-j c;unfold c;lia
  have aj:4*c+2*o+a%2<=P+6*C+i+a+4*e:=by
   have aw:2*Q+o-3<=4*C:=by
    have h1:o-1<=2*(o/2):=by clear*-;lia
    have h2:Q-o/2-1<=2*((Q-o/2)/2):=by clear*-;lia
    linarith only[hcq,h1,h2]
   have av:4*C>=2*c+2*o+e+i-a-3:=by linarith only[aw,w]
   by_contra bad
   have d:e=0:=by
    rcases he with d|e1
    . exact d
    . have an : a % 2 <= 1:=by clear*-;lia
      have aA : 0 <= i:=by rcases p with rfl|rfl <;> norm_num
      linarith only[av,v,bad,ho,aA,an,e1]
   have os:o%2=c%2:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by
    rw[show o-c=2*(x-g) by linarith only[n,d]];exact Int.mul_emod_right 2 _)
   have f:a%2=(c+i)%2:=Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (by
    rw[show a-(c+i)=2*(-R-c-i) by linarith only[t]];exact Int.mul_emod_right 2 _)
   have ax : (i=0/\o%2=0/\a%2=0)\/(i=0/\o%2=1/\a%2=1)\/(i=1/\o%2=0/\a%2=1)\/(i=1/\o%2=1/\a%2=0):=by
    have ag:o%2=0\/o%2=1:=by clear*-;lia
    have an:a%2=0\/a%2=1:=by clear*-;lia
    have ao:c%2=o%2:=os.symm;rcases p with rfl|rfl
    . rw[add_zero,ao] at f;rcases ag with h1|h1 <;> [left;(right;left)] <;> exact ⟨rfl,h1,f.trans h1⟩
    . have aF:(c+1)%2=1-o%2:=by
       have : (c+1)%2=(c%2+1)%2:=Int.add_emod c 1 2;rw[this,ao];rcases ag with h1|h1 <;> rw[h1] <;> decide
      rw[aF] at f;obtain h1|h1:=ag
      . right;right;left;exact ⟨rfl,h1,by rw[f,h1];decide⟩
      . right;right;right;exact ⟨rfl,h1,by rw[f,h1];decide⟩
   have l:o=2*(o/2)+o%2:=by clear*-;lia
   have z:c=2*(c/2)+o%2:=by have h2:c=2*(c/2)+c%2:=(by clear*-;omega);linarith only[h2,os]
   have q:a=2*(a/2)+a%2:=by clear*-;lia
   have ac:P=o/2+2*((P-o/2)/2)+(P-o/2)%2:=by have h2:P-o/2=2*((P-o/2)/2)+(P-o/2)%2:=(by clear*-;omega);linarith only[h2]
   have al:Q=o/2+2*((Q-o/2)/2)+(Q-o/2)%2:=by have h2:Q-o/2=2*((Q-o/2)/2)+(Q-o/2)%2:=(by clear*-;omega);linarith only[h2]
   have aD:(P-o/2)%2=0\/(P-o/2)%2=1:=by clear*-;lia
   have aE:(Q-o/2)%2=0\/(Q-o/2)%2=1:=by clear*-;lia
   have au:4*c+2*o+a%2>P+6*C+i+a:=by linarith only[bad,d]
   have az:a<=2*o+1+i:=by linarith only[hah,hy',hh]
   have r (dp dq:ℤ) (hpB:2*P>=2*c+a-o-i+2*dp) (hqB:2*Q>=2*c+o+i-a+2*dq)
     (hextra : (dp=1/\dq=1/\0<a) \/ (dp=0/\dq=1/\0<a/\2*o+i<=a) \/
               (dp=1/\dq=0/\a=0) \/ (dp=0/\dq=0/\a=0/\2*o+i<=a) \/
               (dp=0/\dq=0/\(a<=i-o%2\/2*o+i+o%2<=a))) : False :=
    uCDk (o/2) (o%2) (c/2) (a/2) (a%2) ((P-o/2)/2) ((P-o/2)%2) ((Q-o/2)/2) ((Q-o/2)%2) C i dp dq
     ax aD aE hcp hcq
     (by linarith only[hpB,l,z,q,ac]) (by linarith only[hqB,l,z,q,al])
     (by linarith only[au,l,z,q,ac]) (by linarith only[ho,l]) (by linarith only[ha,q])
     (by linarith only[hs,z]) (by linarith only[hp,ac]) (by linarith only[hp',ac])
     (by linarith only[hq,al]) (by linarith only[az,l,q])
     (by rw[<-l,<-q];exact hextra)
   by_cases xp:0< x
   .by_cases ad:0< a
    .have ak:=extra ad xp
     by_cases s:0< h+i
     .have ae:=ah s xp
      exact r 1 1 (by linarith only[ae,d]) (by linarith only[ak,d]) (Or.inl ⟨rfl,rfl,ad⟩)
     .have af:2*o+i<=a:=by linarith only[hh,s,hah,hy]
      exact r 0 1 (by linarith only[v,d]) (by linarith only[ak,d]) (Or.inr (Or.inl ⟨rfl,rfl,ad,af⟩))
    .have am:a=0:=by linarith only[ha,ad]
     by_cases s:0< h+i
     .have ae:=ah s xp
      exact r 1 0 (by linarith only[ae,d]) (by linarith only[w,d]) (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,am⟩)))
     .have af:2*o+i<=a:=by linarith only[hh,s,hah,hy]
      exact r 0 0 (by linarith only[v,d]) (by linarith only[w,d]) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,am,af⟩))))
   .have aq:x=0:=by linarith only[hx,xp]
    have aG:a<=i-o%2\/2*o+i+o%2<=a:=by
     obtain hpq|hpq:=le_total P Q
     . rw[min_eq_left hpq] at oddMin;left;linarith only[oddMin,n,v,d,aq,l]
     . rw[min_eq_right hpq] at oddMin;right;linarith only[oddMin,n,w,d,aq,l]
    exact r 0 0 (by linarith only[v,d]) (by linarith only[w,d]) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,aG⟩))))
  dsimp only[c,e] at aj;linarith only[aj,hl,hk,allow.2]
 .have hc:o/2<=C:=by clear*-hcp hp';lia
  have ab:a<=2*o+1+i:=by lia
  clear*-hp hp' hc p ho ha neg pos hm hk hl j ab allow one;have bound:loss<=k+4*i:=by clear*-hk hl hm j;lia
  by_contra bad
  have exc:(i=0/\o=1/\a<=1)\/(b=1/\o=1/\a<=1)\/(i=1/\o= -1/\a=0):=by
   clear*-hp hp' hc bound ho ha bad p ab allow;rcases p with h|h<;>lia
  rcases exc with ⟨i0,oo,aa⟩|⟨b1,oo,aa⟩|⟨i1,oo,aa⟩
  .apply pos i0 oo aa
   all_goals clear*-i0 oo aa bad ha hm hk hl hp hc j allow;lia
  .have kk:k= -2/\loss=2:=by clear*-oo aa bad ha hm hk hl hp hc j b1 allow p;lia
   have:=one b1 oo kk.1 kk.2
   lia
  .apply neg oo aa
   all_goals clear*-i1 oo aa bad ha hm hk hl hp hc j allow;lia
end
section
set_option maxHeartbeats 900000
set_option maxRecDepth 4600
end
end ujB
end SubmissionBinaryLower
end ProximityPrize
end
end
section
namespace ProximityPrize.SubmissionBinaryLower.ubQ
set_option maxHeartbeats 1800000
structure AlphaCompanionOrderRows (o g a h y m k Q loss R T θ g₁ z d₂ Z piBound zd i e:ℤ):Prop where
 site:(e=0/\i=0)\/(e=1/\i=0)\/(e=1/\i=1)
 parity37:0 < m→a+e-i < m->(a+e-i-m)%2=0
 leading:0<=a
 middle: -i<=h
 factor:a+h=2*o+y
 wronskian:θ=o+2*g
 plane:0<=m
 plane_upper:m<=2*θ
 determinant:2*((m+1)/2)-2*i<=k
 companion:loss<=max 0 (2*m-θ)+2*i
 source:y=0\/y=1
 second_source:z=0\/z=1
 denominator:0<=zd
 second_factor:o=2*d₂+z
 second_wronskian:Q=d₂+2*g₁
 polar:θ-m<(m+1)/2->θ-m-i-a=2*R
 polar_lower:min ((m+1)/2) (θ-m)-i<=a+2*R
 leading_odd:o+g-a-R-(max 0 (θ-(m+1)/2-a)+1)/2<=Q
 quartic:piBound=max (a+3*i) (max (4*m+4*i-e) (2*m+a+2*i-h))
 fourth: -(piBound+1)<=4*T
 second_companion:0<Z ->
  Z<=max (-(zd+R)) (-(g₁+T))/\4*Z<=max (piBound-4*zd) (-z-4*T)
end ubQ
end SubmissionBinaryLower
end ProximityPrize
end
