import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ubQ
lemma lhr (o g a h yy m k P Q Di R T th ep pb pa N zz e2 wp Z v zd:ℤ)
  (h0:(a>=0))
  (h1:(h>=0))
  (h2:((a+h)=((2*o)+yy)))
  (h3:(th=(o+(2*g))))
  (h4:(m>=0))
  (h5:(m<=(2*th)))
  (h6:(ep=((m+1)/2)))
  (h7:(k>=((2*ep)-0)))
  (h8:(Di<=((max 0 ((2*m)-th))+0)))
  (h9:((yy=0)\/(yy=1)))
  (rR:((zz=0)\/(zz=1)))
  (lW:(zd>=0))
  (qG:(o=((2*e2)+zz)))
  (DW:(Q=(e2+(2*N))))
  (BO:(pb=(((max 0 (th-ep-h-0))+1)/2)))
  (Gh:(pa=(((max 0 (th-ep-a))+1)/2)))
  (Cl:((ep>(th-m))->((th-m-0-a)=(2*R))))
  (mD:(Q>=((o+g)-a-R-pa)))
  (lO:(wp>=0))
  (sU:(P=(e2+(2*wp))))
  (tV:(P>=(g-0-R-pb)))
  (lJ:(v=(max a (max ((4*m)-1) (((2*m)+a)-h)))))
  (BT:((4*T)>=(-(v+1))))
  (My:((Z>0)->((Z<=(max (-(zd+R)) (-(N+T))))/\((4*Z)<=(max (v-(4*zd)) (-(zz+(4*T))))))))
  :(((2*Di)+(2*Z))<=((4*k)+P+e2+0)):=by
 by_cases e:(ep>(th-m))
 ·have n:=Cl e
  clear Cl
  by_cases O:(Z>0)
  ·obtain⟨j,f⟩:=My O
   clear My
   by_cases wU:(0<=((2*m)-th))
   ·rw[max_eq_right wU] at h8
    by_cases z:(0<=(th-ep-h-0))
    ·rw[max_eq_right z] at BO
     by_cases J:(0<=(th-ep-a))
     ·rw[max_eq_right J] at Gh
      by_cases wV:(((4*m)-1)<=(((2*m)+a)-h))
      ·rw[max_eq_right wV] at lJ
       clear*-wV J e h1 h0
       omega
      ·rw[max_eq_left (le_of_not_ge wV)] at lJ
       by_cases wW:(a<=((4*m)-1))
       ·rw[max_eq_right wW] at lJ
        by_cases xW:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xW] at j
         clear*-j n BT lJ tV mD Gh BO DW h8 h7 h6 h5 h3 h1 h0
         omega
        ·rw[max_eq_left (le_of_not_ge xW)] at j
         clear*-J j O n tV BO qG lW rR h8 h7 h6 h3 h1 h0
         omega
       ·rw[max_eq_left (le_of_not_ge wW)] at lJ
        clear*-wW J z e h1
        omega
     ·rw[max_eq_left (le_of_not_ge J)] at Gh
      by_cases X:(((4*m)-1)<=(((2*m)+a)-h))
      ·rw[max_eq_right X] at lJ
       by_cases wX:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right wX] at lJ
        by_cases Y:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right Y] at j
         by_cases wY:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wY] at f
          clear*-f n e BT lJ tV BO qG h8 h7 h6 h5 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge wY)] at f
          clear*-Y f n e BT lJ tV mD Gh BO DW h8 h7 h6 h5 h3 h1
          omega
        ·rw[max_eq_left (le_of_not_ge Y)] at j
         by_cases wZ:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wZ] at f
          clear*-f n e BT lJ tV BO qG h8 h7 h6 h5 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge wZ)] at f
          clear*-z f n e lJ tV BO qG lW rR h8 h7 h6 h3 h1
          omega
       ·rw[max_eq_left (le_of_not_ge wX)] at lJ
        clear*-wX z e h1
        omega
      ·rw[max_eq_left (le_of_not_ge X)] at lJ
       by_cases i:(a<=((4*m)-1))
       ·rw[max_eq_right i] at lJ
        by_cases w0:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right w0] at j
         clear*-j n BT lJ tV mD Gh BO DW h8 h7 h6 h5 h3 h1
         omega
        ·rw[max_eq_left (le_of_not_ge w0)] at j
         clear*-X j n tV BO qG lW rR h8 h7 h6 h5 h3
         omega
       ·rw[max_eq_left (le_of_not_ge i)] at lJ
        clear*-i X J z e
        omega
    ·rw[max_eq_left (le_of_not_ge z)] at BO
     by_cases D:(0<=(th-ep-a))
     ·rw[max_eq_right D] at Gh
      by_cases F:(((4*m)-1)<=(((2*m)+a)-h))
      ·rw[max_eq_right F] at lJ
       clear*-F D z e h0
       omega
      ·rw[max_eq_left (le_of_not_ge F)] at lJ
       by_cases wa:(a<=((4*m)-1))
       ·rw[max_eq_right wa] at lJ
        by_cases w1:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right w1] at j
         clear*-j n BT lJ tV mD Gh BO DW h8 h7 h6 h5 h3 h0
         omega
        ·rw[max_eq_left (le_of_not_ge w1)] at j
         clear*-D j O n tV BO qG lW rR h8 h7 h6 h3 h0
         omega
       ·rw[max_eq_left (le_of_not_ge wa)] at lJ
        clear*-wa D e h0
        omega
     ·rw[max_eq_left (le_of_not_ge D)] at Gh
      by_cases wb:(((4*m)-1)<=(((2*m)+a)-h))
      ·rw[max_eq_right wb] at lJ
       by_cases w2:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right w2] at lJ
        by_cases wc:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wc] at j
         by_cases w3:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right w3] at f
          clear*-f n e BT lJ tV BO qG h8 h7 h6 h5 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge w3)] at f
          clear*-wc z f n e BT lJ tV mD Gh BO DW h8 h7 h6 h5 h3
          omega
        ·rw[max_eq_left (le_of_not_ge wc)] at j
         by_cases w4:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right w4] at f
          clear*-f n e BT lJ tV BO qG h8 h7 h6 h5 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge w4)] at f
          clear*-z f n e lJ tV BO qG lW rR h8 h7 h6 h5 h3
          omega
       ·rw[max_eq_left (le_of_not_ge w2)] at lJ
        by_cases wd:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wd] at j
         by_cases w5:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right w5] at f
          clear*-f n e BT lJ tV BO qG h8 h7 h6 h5 h3
          omega
         ·rw[max_eq_left (le_of_not_ge w5)] at f
          clear*-wd f n e BT lJ tV mD Gh BO DW h8 h7 h6 h5 h3
          omega
        ·rw[max_eq_left (le_of_not_ge wd)] at j
         by_cases w6:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right w6] at f
          clear*-f n e BT lJ tV BO qG h8 h7 h6 h5 h3
          omega
         ·rw[max_eq_left (le_of_not_ge w6)] at f
          clear*-f n e lJ tV BO qG lW rR h8 h7 h6 h5 h3
          omega
      ·rw[max_eq_left (le_of_not_ge wb)] at lJ
       by_cases w7:(a<=((4*m)-1))
       ·rw[max_eq_right w7] at lJ
        by_cases w8:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right w8] at j
         clear*-j n BT lJ tV mD Gh BO DW h8 h7 h6 h5 h3
         omega
        ·rw[max_eq_left (le_of_not_ge w8)] at j
         by_cases we:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right we] at f
          clear*-we D f j n BT lJ tV BO qG h8 h7 h6 h5 h3
          omega
         ·rw[max_eq_left (le_of_not_ge we)] at f
          clear*-f j O lJ tV BO qG lW rR h8 h7 h6 h5 h3
          omega
       ·rw[max_eq_left (le_of_not_ge w7)] at lJ
        by_cases w9:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right w9] at j
         clear*-wb j n e BT lJ sU lO mD Gh DW qG rR h9 h8 h7 h6 h5 h3 h2
         omega
        ·rw[max_eq_left (le_of_not_ge w9)] at j
         by_cases xa:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xa] at f
          clear*-f n e BT lJ tV BO qG h8 h7 h6 h5 h3
          omega
         ·rw[max_eq_left (le_of_not_ge xa)] at f
          clear*-f n e lJ tV BO qG lW rR h8 h7 h6 h5 h3
          omega
   ·rw[max_eq_left (le_of_not_ge wU)] at h8
    clear*-wU e h6 h5
    omega
  ·clear My
   by_cases wf:(0<=((2*m)-th))
   ·rw[max_eq_right wf] at h8
    clear*-O e sU lO qG rR h9 h8 h7 h6 h5 h2 h1 h0
    omega
   ·rw[max_eq_left (le_of_not_ge wf)] at h8
    clear*-wf e h6 h5
    omega
 ·clear Cl
  by_cases d:(Z>0)
  ·obtain⟨c,b⟩:=My d
   clear My
   by_cases l:(0<=((2*m)-th))
   ·rw[max_eq_right l] at h8
    by_cases p:(0<=(th-ep-h-0))
    ·rw[max_eq_right p] at BO
     by_cases u:(0<=(th-ep-a))
     ·rw[max_eq_right u] at Gh
      by_cases wg:(((4*m)-1)<=(((2*m)+a)-h))
      ·rw[max_eq_right wg] at lJ
       by_cases wh:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right wh] at lJ
        by_cases xb:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xb] at c
         by_cases xc:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xc] at b
          clear*-u b d e BT lJ sU lO qG rR h9 h8 h7 h6 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge xc)] at b
          clear*-u b d e lJ sU lO qG lW rR h9 h8 h7 h6 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge xb)] at c
         by_cases xd:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xd] at b
          clear*-u b c d BT lJ tV BO qG lW h8 h7 h6 h4 h3 h1 h0
          omega
         ·rw[max_eq_left (le_of_not_ge xd)] at b
          clear*-u b c d lJ tV BO qG lW rR h8 h7 h6 h3 h1 h0
          omega
       ·rw[max_eq_left (le_of_not_ge wh)] at lJ
        clear*-wh p l h6 h4
        omega
      ·rw[max_eq_left (le_of_not_ge wg)] at lJ
       by_cases wi:(a<=((4*m)-1))
       ·rw[max_eq_right wi] at lJ
        by_cases xe:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xe] at c
         by_cases xf:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xf] at b
          clear*-b d e BT lJ sU lO qG rR h9 h8 h7 h6 h2 h1 h0
          omega
         ·rw[max_eq_left (le_of_not_ge xf)] at b
          clear*-b d e lJ sU lO qG lW rR h9 h8 h7 h6 h2 h1 h0
          omega
        ·rw[max_eq_left (le_of_not_ge xe)] at c
         by_cases xg:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xg] at b
          clear*-b c d e BT lJ tV BO qG lW h8 h7 h6 h5 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge xg)] at b
          clear*-b c d e lJ tV BO qG lW rR h8 h7 h6 h3 h1
          omega
       ·rw[max_eq_left (le_of_not_ge wi)] at lJ
        clear*-wi wg p l h6 h0
        omega
     ·rw[max_eq_left (le_of_not_ge u)] at Gh
      by_cases E:(((4*m)-1)<=(((2*m)+a)-h))
      ·rw[max_eq_right E] at lJ
       by_cases wj:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right wj] at lJ
        by_cases xh:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xh] at c
         by_cases xi:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xi] at b
          clear*-b e BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge xi)] at b
          clear*-b e lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge xh)] at c
         by_cases xj:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xj] at b
          clear*-b e BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge xj)] at b
          clear*-b e lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2 h1
          omega
       ·rw[max_eq_left (le_of_not_ge wj)] at lJ
        clear*-wj p l h6 h4
        omega
      ·rw[max_eq_left (le_of_not_ge E)] at lJ
       by_cases wk:(a<=((4*m)-1))
       ·rw[max_eq_right wk] at lJ
        by_cases xk:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xk] at c
         by_cases xl:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xl] at b
          clear*-E u p b e BT lJ sU lO qG rR h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xl)] at b
          clear*-E u p b e lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
        ·rw[max_eq_left (le_of_not_ge xk)] at c
         by_cases xm:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xm] at b
          clear*-b c d e BT lJ tV BO qG lW h8 h7 h6 h5 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge xm)] at b
          clear*-E u p b c e lJ tV BO qG lW rR h8 h7 h6 h3
          omega
       ·rw[max_eq_left (le_of_not_ge wk)] at lJ
        clear*-wk E u p l h6
        omega
    ·rw[max_eq_left (le_of_not_ge p)] at BO
     by_cases s:(0<=(th-ep-a))
     ·rw[max_eq_right s] at Gh
      by_cases G:(((4*m)-1)<=(((2*m)+a)-h))
      ·rw[max_eq_right G] at lJ
       by_cases wl:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right wl] at lJ
        clear*-wl G s p e
        omega
       ·rw[max_eq_left (le_of_not_ge wl)] at lJ
        by_cases xn:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xn] at c
         by_cases xo:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xo] at b
          clear*-G s p l b d BT lJ rR h6
          omega
         ·rw[max_eq_left (le_of_not_ge xo)] at b
          clear*-G s p l b d lJ lW h6
          omega
        ·rw[max_eq_left (le_of_not_ge xn)] at c
         by_cases xp:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xp] at b
          clear*-s b c d BT lJ tV BO qG lW h8 h7 h6 h5 h4 h3
          omega
         ·rw[max_eq_left (le_of_not_ge xp)] at b
          clear*-G s p l b d lJ lW h6
          omega
      ·rw[max_eq_left (le_of_not_ge G)] at lJ
       by_cases K:(a<=((4*m)-1))
       ·rw[max_eq_right K] at lJ
        by_cases xq:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xq] at c
         by_cases xr:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xr] at b
          clear*-p b d e BT lJ sU lO qG rR h9 h8 h7 h6 h2 h0
          omega
         ·rw[max_eq_left (le_of_not_ge xr)] at b
          clear*-p b d e lJ sU lO qG lW rR h9 h8 h7 h6 h2 h0
          omega
        ·rw[max_eq_left (le_of_not_ge xq)] at c
         by_cases xs:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xs] at b
          clear*-b c d e BT lJ tV BO qG lW h8 h7 h6 h5 h3
          omega
         ·rw[max_eq_left (le_of_not_ge xs)] at b
          clear*-b c d e lJ tV BO qG lW rR h8 h7 h6 h3
          omega
       ·rw[max_eq_left (le_of_not_ge K)] at lJ
        by_cases xt:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xt] at c
         by_cases xu:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xu] at b
          clear*-K s l b d BT lJ rR h6
          omega
         ·rw[max_eq_left (le_of_not_ge xu)] at b
          clear*-K s l b d lJ lW h6
          omega
        ·rw[max_eq_left (le_of_not_ge xt)] at c
         by_cases xv:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xv] at b
          clear*-s b c d BT lJ tV BO qG lW h8 h7 h6 h5 h4 h3
          omega
         ·rw[max_eq_left (le_of_not_ge xv)] at b
          clear*-K s l b d lJ lW h6
          omega
     ·rw[max_eq_left (le_of_not_ge s)] at Gh
      by_cases H:(((4*m)-1)<=(((2*m)+a)-h))
      ·rw[max_eq_right H] at lJ
       by_cases x:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right x] at lJ
        by_cases xw:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xw] at c
         by_cases xx:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xx] at b
          clear*-x p b e BT lJ sU lO qG rR h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xx)] at b
          clear*-x p b e lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
        ·rw[max_eq_left (le_of_not_ge xw)] at c
         by_cases xy:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xy] at b
          clear*-x p b e BT lJ sU lO qG rR h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xy)] at b
          clear*-x p b e lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
       ·rw[max_eq_left (le_of_not_ge x)] at lJ
        by_cases xz:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xz] at c
         by_cases xA:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xA] at b
          clear*-x l b BT lJ sU lO qG rR h9 h8 h7 h6 h5 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xA)] at b
          clear*-p b lJ sU lO qG lW rR h9 h8 h7 h6 h5 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge xz)] at c
         by_cases xB:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xB] at b
          clear*-x l b e BT lJ sU lO qG rR h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xB)] at b
          clear*-p b lJ sU lO qG lW rR h9 h8 h7 h6 h5 h4 h2
          omega
      ·rw[max_eq_left (le_of_not_ge H)] at lJ
       by_cases xC:(a<=((4*m)-1))
       ·rw[max_eq_right xC] at lJ
        by_cases xD:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xD] at c
         by_cases xE:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xE] at b
          clear*-b d e BT lJ sU lO qG rR h9 h8 h7 h6 h2 h1 h0
          omega
         ·rw[max_eq_left (le_of_not_ge xE)] at b
          clear*-s p b d e lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
        ·rw[max_eq_left (le_of_not_ge xD)] at c
         by_cases xF:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xF] at b
          clear*-b c d e BT lJ tV BO qG lW h8 h7 h6 h5 h3
          omega
         ·rw[max_eq_left (le_of_not_ge xF)] at b
          clear*-b c d e lJ tV BO qG lW rR h8 h7 h6 h3
          omega
       ·rw[max_eq_left (le_of_not_ge xC)] at lJ
        by_cases xG:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xG] at c
         by_cases xH:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xH] at b
          clear*-H b d BT lJ sU lO qG h9 h8 h7 h6 h5 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xH)] at b
          clear*-H b d lJ sU lO qG lW rR h9 h8 h7 h6 h5 h2
          omega
        ·rw[max_eq_left (le_of_not_ge xG)] at c
         by_cases xI:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xI] at b
          clear*-H b d BT lJ sU lO qG h9 h8 h7 h6 h5 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xI)] at b
          clear*-H b d lJ sU lO qG lW rR h9 h8 h7 h6 h5 h2
          omega
   ·rw[max_eq_left (le_of_not_ge l)] at h8
    by_cases q:(0<=(th-ep-h-0))
    ·rw[max_eq_right q] at BO
     by_cases y:(0<=(th-ep-a))
     ·rw[max_eq_right y] at Gh
      by_cases C:(((4*m)-1)<=(((2*m)+a)-h))
      ·rw[max_eq_right C] at lJ
       by_cases L:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right L] at lJ
        by_cases xJ:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xJ] at c
         by_cases xK:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xK] at b
          clear*-b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge xK)] at b
          clear*-b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge xJ)] at c
         by_cases xL:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xL] at b
          clear*-b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge xL)] at b
          clear*-b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2 h1
          omega
       ·rw[max_eq_left (le_of_not_ge L)] at lJ
        by_cases xM:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xM] at c
         by_cases xN:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xN] at b
          clear*-b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge xN)] at b
          clear*-L b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge xM)] at c
         by_cases xO:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xO] at b
          clear*-L b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xO)] at b
          clear*-L b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
      ·rw[max_eq_left (le_of_not_ge C)] at lJ
       by_cases xP:(a<=((4*m)-1))
       ·rw[max_eq_right xP] at lJ
        by_cases xQ:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xQ] at c
         by_cases xR:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xR] at b
          clear*-C b d BT lJ sU lO qG rR h9 h8 h7 h6 h2 h0
          omega
         ·rw[max_eq_left (le_of_not_ge xR)] at b
          clear*-b d lJ sU lO qG lW rR h9 h8 h7 h6 h2 h1 h0
          omega
        ·rw[max_eq_left (le_of_not_ge xQ)] at c
         by_cases xS:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xS] at b
          clear*-b c d BT lJ tV BO qG lW h8 h7 h6 h4 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge xS)] at b
          clear*-b c d lJ tV BO qG lW rR h8 h7 h6 h3 h1
          omega
       ·rw[max_eq_left (le_of_not_ge xP)] at lJ
        by_cases xT:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right xT] at c
         by_cases xU:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xU] at b
          clear*-C b d BT lJ sU lO qG h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge xU)] at b
          clear*-C b d lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge xT)] at c
         by_cases xV:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right xV] at b
          clear*-C b c d BT lJ tV BO qG lW h8 h7 h6 h4 h3
          omega
         ·rw[max_eq_left (le_of_not_ge xV)] at b
          clear*-C b c d lJ tV BO qG lW rR h8 h7 h6 h4 h3
          omega
     ·rw[max_eq_left (le_of_not_ge y)] at Gh
      by_cases t:(((4*m)-1)<=(((2*m)+a)-h))
      ·rw[max_eq_right t] at lJ
       by_cases A:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right A] at lJ
        by_cases wm:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wm] at c
         by_cases wn:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wn] at b
          clear*-b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge wn)] at b
          clear*-b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge wm)] at c
         by_cases wo:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wo] at b
          clear*-b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2 h1
          omega
         ·rw[max_eq_left (le_of_not_ge wo)] at b
          clear*-b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2 h1
          omega
       ·rw[max_eq_left (le_of_not_ge A)] at lJ
        by_cases wq:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wq] at c
         by_cases wr:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wr] at b
          clear*-A b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wr)] at b
          clear*-A b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge wq)] at c
         by_cases ws:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right ws] at b
          clear*-A b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge ws)] at b
          clear*-A b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
      ·rw[max_eq_left (le_of_not_ge t)] at lJ
       by_cases M:(a<=((4*m)-1))
       ·rw[max_eq_right M] at lJ
        by_cases wt:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wt] at c
         by_cases wu:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wu] at b
          clear*-t y q l b d BT lJ sU lO qG h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wu)] at b
          clear*-t y q l b lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
        ·rw[max_eq_left (le_of_not_ge wt)] at c
         by_cases wv:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wv] at b
          clear*-b c d BT lJ tV BO qG lW h8 h7 h6 h4 h3 h1
          omega
         ·rw[max_eq_left (le_of_not_ge wv)] at b
          clear*-t y q l b c lJ tV BO qG lW rR h8 h7 h6 h3
          omega
       ·rw[max_eq_left (le_of_not_ge M)] at lJ
        by_cases ww:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right ww] at c
         by_cases wx:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wx] at b
          clear*-t y q b d BT lJ sU lO qG h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wx)] at b
          clear*-M t y q b lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
        ·rw[max_eq_left (le_of_not_ge ww)] at c
         by_cases wy:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wy] at b
          clear*-t b c d BT lJ tV BO qG lW h8 h7 h6 h4 h3
          omega
         ·rw[max_eq_left (le_of_not_ge wy)] at b
          clear*-M t y q b c lJ tV BO qG lW rR h8 h7 h6 h3
          omega
    ·rw[max_eq_left (le_of_not_ge q)] at BO
     by_cases r:(0<=(th-ep-a))
     ·rw[max_eq_right r] at Gh
      by_cases I:(((4*m)-1)<=(((2*m)+a)-h))
      ·rw[max_eq_right I] at lJ
       by_cases S:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right S] at lJ
        clear*-S I r q l h6
        omega
       ·rw[max_eq_left (le_of_not_ge S)] at lJ
        by_cases wz:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wz] at c
         by_cases wA:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wA] at b
          clear*-r q b d BT lJ sU lO qG h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wA)] at b
          clear*-r q b d lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge wz)] at c
         by_cases wB:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wB] at b
          clear*-r b c d BT lJ tV BO qG lW h8 h7 h6 h4 h3
          omega
         ·rw[max_eq_left (le_of_not_ge wB)] at b
          clear*-r b c d lJ tV BO qG lW rR h8 h7 h6 h4 h3
          omega
      ·rw[max_eq_left (le_of_not_ge I)] at lJ
       by_cases U:(a<=((4*m)-1))
       ·rw[max_eq_right U] at lJ
        by_cases wC:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wC] at c
         by_cases wD:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wD] at b
          clear*-U q l b d BT lJ sU lO qG h9 h8 h7 h6 h2 h0
          omega
         ·rw[max_eq_left (le_of_not_ge wD)] at b
          clear*-q l b d lJ sU lO qG lW rR h9 h8 h7 h6 h2 h0
          omega
        ·rw[max_eq_left (le_of_not_ge wC)] at c
         by_cases wE:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wE] at b
          clear*-b c d BT lJ tV BO qG lW h8 h7 h6 h5 h4 h3
          omega
         ·rw[max_eq_left (le_of_not_ge wE)] at b
          clear*-l b c d lJ tV BO qG lW rR h8 h7 h6 h3
          omega
       ·rw[max_eq_left (le_of_not_ge U)] at lJ
        by_cases wF:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wF] at c
         by_cases wG:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wG] at b
          clear*-I b d BT lJ sU lO qG h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wG)] at b
          clear*-I b d lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge wF)] at c
         by_cases wH:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wH] at b
          clear*-r b c d BT lJ tV BO qG lW h8 h7 h6 h4 h3
          omega
         ·rw[max_eq_left (le_of_not_ge wH)] at b
          clear*-r b c d lJ tV BO qG lW rR h8 h7 h6 h4 h3
          omega
     ·rw[max_eq_left (le_of_not_ge r)] at Gh
      by_cases w:(((4*m)-1)<=(((2*m)+a)-h))
      ·rw[max_eq_right w] at lJ
       by_cases B:(a<=(((2*m)+a)-h))
       ·rw[max_eq_right B] at lJ
        by_cases wI:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wI] at c
         by_cases wJ:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wJ] at b
          clear*-B q l b BT lJ sU lO qG rR h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wJ)] at b
          clear*-B q l b lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
        ·rw[max_eq_left (le_of_not_ge wI)] at c
         by_cases wK:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wK] at b
          clear*-B q l b BT lJ sU lO qG rR h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wK)] at b
          clear*-B q l b lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
       ·rw[max_eq_left (le_of_not_ge B)] at lJ
        by_cases wL:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wL] at c
         by_cases wM:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wM] at b
          clear*-q l b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wM)] at b
          clear*-q l b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge wL)] at c
         by_cases wN:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wN] at b
          clear*-q l b BT lJ sU lO qG rR h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wN)] at b
          clear*-q l b lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
      ·rw[max_eq_left (le_of_not_ge w)] at lJ
       by_cases V:(a<=((4*m)-1))
       ·rw[max_eq_right V] at lJ
        by_cases wO:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wO] at c
         by_cases wP:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wP] at b
          clear*-V w r l b d BT lJ sU lO qG h9 h8 h7 h6 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wP)] at b
          clear*-r q l b d lJ sU lO qG lW rR h9 h8 h7 h6 h2
          omega
        ·rw[max_eq_left (le_of_not_ge wO)] at c
         by_cases wQ:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wQ] at b
          clear*-b c d BT lJ tV BO qG lW h8 h7 h6 h5 h4 h3
          omega
         ·rw[max_eq_left (le_of_not_ge wQ)] at b
          clear*-l b c d lJ tV BO qG lW rR h8 h7 h6 h3
          omega
       ·rw[max_eq_left (le_of_not_ge V)] at lJ
        by_cases wR:((-(zd+R))<=(-(N+T)))
        ·rw[max_eq_right wR] at c
         by_cases wS:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wS] at b
          clear*-w b d BT lJ sU lO qG h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wS)] at b
          clear*-w b d lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
        ·rw[max_eq_left (le_of_not_ge wR)] at c
         by_cases wT:((v-(4*zd))<=(-(zz+(4*T))))
         ·rw[max_eq_right wT] at b
          clear*-w b d BT lJ sU lO qG h9 h8 h7 h6 h4 h2
          omega
         ·rw[max_eq_left (le_of_not_ge wT)] at b
          clear*-w b d lJ sU lO qG lW rR h9 h8 h7 h6 h4 h2
          omega
  ·clear My
   by_cases W:(0<=((2*m)-th))
   ·rw[max_eq_right W] at h8
    clear*-W d sU lO qG rR h9 h8 h7 h6 h5 h2 h1 h0
    omega
   ·rw[max_eq_left (le_of_not_ge W)] at h8
    clear*-d sU lO qG rR h9 h8 h7 h6 h4 h2 h1 h0
    omega
