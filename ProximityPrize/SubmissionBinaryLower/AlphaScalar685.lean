import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
namespace ProximityPrize.SubmissionBinaryLower.ubQ
lemma lhv (o g a h yy m k Q Di R T J ep pa C zz e2 Z P zd:ℤ)
  (h0:(a>=0))
  (h1:(h ≥ -1))
  (h2:((a+h)=((2*o)+yy)))
  (h3:(J=(o+(2*g))))
  (h4:(m>=0))
  (h5:(ep=((m+1)/2)))
  (h6:(k>=((2*ep)-2)))
  (h7:(Di<=((max 0 ((2*m)-J))+2)))
  (h8:(zd>=0))
  (h9:(o=((2*e2)+zz)))
  (rR:(Q=(e2+(2*C))))
  (lW:(pa=(((max 0 (J-ep-a))+1)/2)))
  (qG:((ep>(J-m))->((J-m-1-a)=(2*R))))
  (DW:((a+(2*R))>=((min ep (J-m))-1)))
  (BO:(Q>=((o+g)-a-R-pa)))
  (Gh:(yy=(if (g>0) then 1 else 0)))
  (Cl:(zz=(if (C>0) then 1 else 0)))
  (mD:(g=C))
  (lO:(P=(max (a+3) (max ((4*m)+3) (((2*m)+a+2)-h)))))
  (sU:((4*T)>=(-(P+1))))
  (tV:((Z>0)->((Z<=(max (-(zd+R)) (-(C+T))))/\((4*Z)<=(max (P-(4*zd)) (-(zz+(4*T))))))))
  :(((3*Di)+(18*Z))<=((18*k)+(4*a)+(6*e2)+60)):=by
 by_cases d:(ep>(J-m))
 ·have p:=qG d
  clear qG
  by_cases D:(Z>0)
  ·obtain⟨e,r⟩:=tV D
   clear tV
   by_cases j:(g>0)
   ·rw[if_pos j] at Gh
    by_cases O:(C>0)
    ·rw[if_pos O] at Cl
     by_cases wN:(0<=((2*m)-J))
     ·rw[max_eq_right wN] at h7
      by_cases E:(0<=(J-ep-a))
      ·rw[max_eq_right E] at lW
       by_cases wO:(ep<=(J-m))
       ·rw[min_eq_left wO] at DW
        clear*-wO d
        omega
       ·rw[min_eq_right (le_of_not_ge wO)] at DW
        by_cases wP:(((4*m)+3)<=(((2*m)+a+2)-h))
        ·rw[max_eq_right wP] at lO
         clear*-wP E j d Gh h5 h3 h2 h1
         omega
        ·rw[max_eq_left (le_of_not_ge wP)] at lO
         by_cases wQ:((a+3)<=((4*m)+3))
         ·rw[max_eq_right wQ] at lO
          by_cases xz:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right xz] at e
           clear*-E e p sU lO mD BO lW rR h7 h6 h5 h3 h0
           omega
          ·rw[max_eq_left (le_of_not_ge xz)] at e
           clear*-j e d Cl Gh DW h9 h8 h7 h6 h5 h3 h2 h1 h0
           omega
         ·rw[max_eq_left (le_of_not_ge wQ)] at lO
          clear*-wQ j d Gh h5 h3 h2 h1 h0
          omega
      ·rw[max_eq_left (le_of_not_ge E)] at lW
       by_cases S:(ep<=(J-m))
       ·rw[min_eq_left S] at DW
        clear*-S d
        omega
       ·rw[min_eq_right (le_of_not_ge S)] at DW
        by_cases U:(((4*m)+3)<=(((2*m)+a+2)-h))
        ·rw[max_eq_right U] at lO
         by_cases V:((a+3)<=(((2*m)+a+2)-h))
         ·rw[max_eq_right V] at lO
          by_cases wR:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right wR] at e
           clear*-O j e d sU lO Cl Gh h9 h7 h6 h5 h3 h2 h1 h0
           omega
          ·rw[max_eq_left (le_of_not_ge wR)] at e
           clear*-j e d Cl Gh DW h9 h8 h7 h6 h5 h3 h2 h1 h0
           omega
         ·rw[max_eq_left (le_of_not_ge V)] at lO
          clear*-V U j d Gh h5 h3 h2 h1
          omega
        ·rw[max_eq_left (le_of_not_ge U)] at lO
         by_cases W:((a+3)<=((4*m)+3))
         ·rw[max_eq_right W] at lO
          by_cases wS:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right wS] at e
           clear*-e p sU lO mD Cl Gh BO lW rR h9 h7 h6 h5 h3 h2 h1 h0
           omega
          ·rw[max_eq_left (le_of_not_ge wS)] at e
           clear*-j e d Cl Gh DW h9 h8 h7 h6 h5 h3 h2 h1 h0
           omega
         ·rw[max_eq_left (le_of_not_ge W)] at lO
          clear*-W E j d Gh h5 h3 h2 h1
          omega
     ·rw[max_eq_left (le_of_not_ge wN)] at h7
      clear*-wN j d Gh h5 h3 h2 h1 h0
      omega
    ·rw[if_neg O] at Cl
     clear*-O j mD
     omega
   ·rw[if_neg j] at Gh
    by_cases G:(C>0)
    ·rw[if_pos G] at Cl
     clear*-G j mD
     omega
    ·rw[if_neg G] at Cl
     by_cases X:(0<=((2*m)-J))
     ·rw[max_eq_right X] at h7
      by_cases wT:(0<=(J-ep-a))
      ·rw[max_eq_right wT] at lW
       clear*-j p d mD Cl BO lW rR h9 h3
       omega
      ·rw[max_eq_left (le_of_not_ge wT)] at lW
       by_cases Y:(ep<=(J-m))
       ·rw[min_eq_left Y] at DW
        clear*-Y d
        omega
       ·rw[min_eq_right (le_of_not_ge Y)] at DW
        by_cases H:(((4*m)+3)<=(((2*m)+a+2)-h))
        ·rw[max_eq_right H] at lO
         by_cases i:((a+3)<=(((2*m)+a+2)-h))
         ·rw[max_eq_right i] at lO
          by_cases wU:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right wU] at e
           by_cases wV:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right wV] at r
            clear*-r e p d sU lO mD Cl Gh BO lW rR h9 h7 h6 h5 h3 h2 h1
            omega
           ·rw[max_eq_left (le_of_not_ge wV)] at r
            clear*-j r p d lO mD Cl Gh BO lW rR h9 h8 h7 h6 h5 h3 h2 h1
            omega
          ·rw[max_eq_left (le_of_not_ge wU)] at e
           by_cases wW:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right wW] at r
            clear*-r e p d sU lO mD Cl Gh BO lW rR h9 h8 h7 h6 h5 h3 h2 h1
            omega
           ·rw[max_eq_left (le_of_not_ge wW)] at r
            clear*-r e p d lO mD Cl Gh BO lW rR h9 h8 h7 h6 h5 h3 h2 h1
            omega
         ·rw[max_eq_left (le_of_not_ge i)] at lO
          clear*-i p d mD Cl Gh BO lW rR h9 h5 h3 h2
          omega
        ·rw[max_eq_left (le_of_not_ge H)] at lO
         by_cases F:((a+3)<=((4*m)+3))
         ·rw[max_eq_right F] at lO
          by_cases wX:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right wX] at e
           clear*-G e p d sU lO mD Cl Gh BO lW rR h9 h7 h6 h5 h3 h2 h1
           omega
          ·rw[max_eq_left (le_of_not_ge wX)] at e
           clear*-H j e mD Cl Gh BO DW lW rR h9 h8 h7 h6 h5 h3 h2 h1
           omega
         ·rw[max_eq_left (le_of_not_ge F)] at lO
          clear*-F H p d mD Cl Gh BO lW rR h9 h5 h3 h2
          omega
     ·rw[max_eq_left (le_of_not_ge X)] at h7
      clear*-X d h5 h4
      omega
  ·clear tV
   by_cases s:(g>0)
   ·rw[if_pos s] at Gh
    by_cases wa:(C>0)
    ·rw[if_pos wa] at Cl
     by_cases wY:(0<=((2*m)-J))
     ·rw[max_eq_right wY] at h7
      clear*-s D d Cl Gh h9 h7 h6 h5 h3 h2 h1 h0
      omega
     ·rw[max_eq_left (le_of_not_ge wY)] at h7
      clear*-s D d Cl Gh h9 h7 h6 h5 h3 h2 h1 h0
      omega
    ·rw[if_neg wa] at Cl
     clear*-wa s mD
     omega
   ·rw[if_neg s] at Gh
    by_cases wb:(C>0)
    ·rw[if_pos wb] at Cl
     clear*-wb s mD
     omega
    ·rw[if_neg wb] at Cl
     by_cases wZ:(0<=((2*m)-J))
     ·rw[max_eq_right wZ] at h7
      by_cases w0:(0<=(J-ep-a))
      ·rw[max_eq_right w0] at lW
       clear*-s p d mD Cl BO lW rR h9 h3
       omega
      ·rw[max_eq_left (le_of_not_ge w0)] at lW
       clear*-s D p d mD Cl Gh BO lW rR h9 h7 h6 h5 h3 h2 h1
       omega
     ·rw[max_eq_left (le_of_not_ge wZ)] at h7
      clear*-D Cl Gh h9 h7 h6 h5 h4 h2 h1 h0
      omega
 ·clear qG
  by_cases t:(Z>0)
  ·obtain⟨b,c⟩:=tV t
   clear tV
   by_cases f:(g>0)
   ·rw[if_pos f] at Gh
    by_cases l:(C>0)
    ·rw[if_pos l] at Cl
     by_cases q:(0<=((2*m)-J))
     ·rw[max_eq_right q] at h7
      by_cases y:(0<=(J-ep-a))
      ·rw[max_eq_right y] at lW
       by_cases wc:(ep<=(J-m))
       ·rw[min_eq_left wc] at DW
        by_cases wd:(((4*m)+3)<=(((2*m)+a+2)-h))
        ·rw[max_eq_right wd] at lO
         clear*-wd y q f Gh h5 h3 h2 h1
         omega
        ·rw[max_eq_left (le_of_not_ge wd)] at lO
         by_cases we:((a+3)<=((4*m)+3))
         ·rw[max_eq_right we] at lO
          by_cases w1:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right w1] at b
           clear*-l b d sU lO mD Cl Gh h9 h7 h6 h5 h3 h2 h1 h0
           omega
          ·rw[max_eq_left (le_of_not_ge w1)] at b
           clear*-q f b Cl Gh DW h9 h8 h7 h6 h5 h4 h3 h2 h1
           omega
         ·rw[max_eq_left (le_of_not_ge we)] at lO
          clear*-we q f Gh h3 h2 h1
          omega
       ·rw[min_eq_right (le_of_not_ge wc)] at DW
        clear*-wc d
        omega
      ·rw[max_eq_left (le_of_not_ge y)] at lW
       by_cases wf:(ep<=(J-m))
       ·rw[min_eq_left wf] at DW
        by_cases I:(((4*m)+3)<=(((2*m)+a+2)-h))
        ·rw[max_eq_right I] at lO
         by_cases wg:((a+3)<=(((2*m)+a+2)-h))
         ·rw[max_eq_right wg] at lO
          by_cases w2:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right w2] at b
           clear*-l f b sU lO Cl Gh h9 h7 h6 h5 h4 h3 h2 h1 h0
           omega
          ·rw[max_eq_left (le_of_not_ge w2)] at b
           clear*-q f b Cl Gh DW h9 h8 h7 h6 h5 h4 h3 h2 h1
           omega
         ·rw[max_eq_left (le_of_not_ge wg)] at lO
          clear*-wg I y q f Gh h5 h3 h2
          omega
        ·rw[max_eq_left (le_of_not_ge I)] at lO
         by_cases wh:((a+3)<=((4*m)+3))
         ·rw[max_eq_right wh] at lO
          by_cases w3:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right w3] at b
           clear*-l b d sU lO mD Cl Gh h9 h7 h6 h5 h3 h2 h1 h0
           omega
          ·rw[max_eq_left (le_of_not_ge w3)] at b
           clear*-q f b Cl Gh DW h9 h8 h7 h6 h5 h4 h3 h2 h1
           omega
         ·rw[max_eq_left (le_of_not_ge wh)] at lO
          clear*-wh I y q f Gh h5 h3 h2
          omega
       ·rw[min_eq_right (le_of_not_ge wf)] at DW
        clear*-wf d
        omega
     ·rw[max_eq_left (le_of_not_ge q)] at h7
      by_cases n:(0<=(J-ep-a))
      ·rw[max_eq_right n] at lW
       by_cases wi:(ep<=(J-m))
       ·rw[min_eq_left wi] at DW
        by_cases wj:(((4*m)+3)<=(((2*m)+a+2)-h))
        ·rw[max_eq_right wj] at lO
         by_cases w4:((a+3)<=(((2*m)+a+2)-h))
         ·rw[max_eq_right w4] at lO
          by_cases w5:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right w5] at b
           clear*-n q b t sU lO mD Cl Gh h9 h7 h6 h5 h3 h2 h1
           omega
          ·rw[max_eq_left (le_of_not_ge w5)] at b
           by_cases w6:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right w6] at c
            clear*-c t sU lO Cl Gh h9 h7 h6 h5 h4 h2 h1
            omega
           ·rw[max_eq_left (le_of_not_ge w6)] at c
            clear*-c b lO Cl Gh DW h9 h8 h7 h6 h5 h4 h2 h1
            omega
         ·rw[max_eq_left (le_of_not_ge w4)] at lO
          by_cases w7:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right w7] at b
           clear*-l b sU lO Cl Gh h9 h7 h6 h5 h4 h2 h1 h0
           omega
          ·rw[max_eq_left (le_of_not_ge w7)] at b
           by_cases w8:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right w8] at c
            clear*-c b sU lO Cl Gh DW h9 h8 h7 h6 h5 h4 h2 h1
            omega
           ·rw[max_eq_left (le_of_not_ge w8)] at c
            clear*-c b lO Cl Gh DW h9 h8 h7 h6 h5 h4 h2 h1
            omega
        ·rw[max_eq_left (le_of_not_ge wj)] at lO
         by_cases wk:((a+3)<=((4*m)+3))
         ·rw[max_eq_right wk] at lO
          by_cases w9:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right w9] at b
           clear*-l b sU lO Cl Gh h9 h7 h6 h5 h2 h1 h0
           omega
          ·rw[max_eq_left (le_of_not_ge w9)] at b
           clear*-wk wj b Cl Gh DW h9 h8 h7 h6 h5 h4 h2
           omega
         ·rw[max_eq_left (le_of_not_ge wk)] at lO
          by_cases xa:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right xa] at b
           clear*-l b sU lO Cl Gh h9 h7 h6 h5 h4 h2 h1 h0
           omega
          ·rw[max_eq_left (le_of_not_ge xa)] at b
           by_cases xb:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right xb] at c
            clear*-c b sU lO Cl Gh DW h9 h8 h7 h6 h5 h4 h2 h1
            omega
           ·rw[max_eq_left (le_of_not_ge xb)] at c
            clear*-c b lO Cl Gh DW h9 h8 h7 h6 h5 h4 h2 h1
            omega
       ·rw[min_eq_right (le_of_not_ge wi)] at DW
        clear*-wi d
        omega
      ·rw[max_eq_left (le_of_not_ge n)] at lW
       by_cases wl:(ep<=(J-m))
       ·rw[min_eq_left wl] at DW
        by_cases v:(((4*m)+3)<=(((2*m)+a+2)-h))
        ·rw[max_eq_right v] at lO
         by_cases z:((a+3)<=(((2*m)+a+2)-h))
         ·rw[max_eq_right z] at lO
          by_cases xc:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right xc] at b
           clear*-l b sU lO Cl Gh h9 h7 h6 h5 h4 h2 h1 h0
           omega
          ·rw[max_eq_left (le_of_not_ge xc)] at b
           by_cases xd:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right xd] at c
            clear*-n f c sU lO Cl Gh h9 h7 h6 h5 h4 h3 h2 h1
            omega
           ·rw[max_eq_left (le_of_not_ge xd)] at c
            clear*-n f c lO Cl Gh h9 h8 h7 h6 h5 h4 h3 h2 h1
            omega
         ·rw[max_eq_left (le_of_not_ge z)] at lO
          by_cases xe:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right xe] at b
           clear*-z n l f b sU lO Cl Gh h9 h7 h6 h5 h4 h3 h2
           omega
          ·rw[max_eq_left (le_of_not_ge xe)] at b
           by_cases xf:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right xf] at c
            clear*-z n f c sU lO Cl Gh h9 h7 h6 h5 h4 h3 h2
            omega
           ·rw[max_eq_left (le_of_not_ge xf)] at c
            clear*-z n f c lO Cl Gh h9 h8 h7 h6 h5 h4 h3 h2
            omega
        ·rw[max_eq_left (le_of_not_ge v)] at lO
         by_cases A:((a+3)<=((4*m)+3))
         ·rw[max_eq_right A] at lO
          by_cases xg:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right xg] at b
           clear*-v n q l b sU lO mD Cl Gh h9 h7 h6 h5 h3 h2
           omega
          ·rw[max_eq_left (le_of_not_ge xg)] at b
           clear*-A v n f b Cl Gh DW h9 h8 h7 h6 h5 h3 h2
           omega
         ·rw[max_eq_left (le_of_not_ge A)] at lO
          by_cases xh:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right xh] at b
           clear*-A v n l b sU lO mD Cl Gh h9 h7 h6 h5 h3 h2
           omega
          ·rw[max_eq_left (le_of_not_ge xh)] at b
           by_cases xi:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right xi] at c
            clear*-v n f c sU lO Cl Gh h9 h7 h6 h5 h3 h2 h1
            omega
           ·rw[max_eq_left (le_of_not_ge xi)] at c
            clear*-A v n f c lO Cl Gh h9 h8 h7 h6 h5 h3 h2
            omega
       ·rw[min_eq_right (le_of_not_ge wl)] at DW
        clear*-wl d
        omega
    ·rw[if_neg l] at Cl
     clear*-l f mD
     omega
   ·rw[if_neg f] at Gh
    by_cases wm:(C>0)
    ·rw[if_pos wm] at Cl
     clear*-wm f mD
     omega
    ·rw[if_neg wm] at Cl
     by_cases w:(0<=((2*m)-J))
     ·rw[max_eq_right w] at h7
      by_cases x:(0<=(J-ep-a))
      ·rw[max_eq_right x] at lW
       by_cases wn:(ep<=(J-m))
       ·rw[min_eq_left wn] at DW
        by_cases wo:(((4*m)+3)<=(((2*m)+a+2)-h))
        ·rw[max_eq_right wo] at lO
         clear*-wo x f Gh h5 h4 h3 h2
         omega
        ·rw[max_eq_left (le_of_not_ge wo)] at lO
         by_cases wp:((a+3)<=((4*m)+3))
         ·rw[max_eq_right wp] at lO
          by_cases xj:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right xj] at b
           by_cases xk:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right xk] at c
            clear*-c b d sU lO mD h9 h7 h6 h5 h4 h3 h0
            omega
           ·rw[max_eq_left (le_of_not_ge xk)] at c
            clear*-c b d sU lO mD Cl h9 h8 h7 h6 h5 h4 h3 h0
            omega
          ·rw[max_eq_left (le_of_not_ge xj)] at b
           clear*-w b mD Cl Gh BO DW lW rR h9 h8 h7 h6 h5 h4 h3 h2 h1
           omega
         ·rw[max_eq_left (le_of_not_ge wp)] at lO
          clear*-wp x w h5 h4
          omega
       ·rw[min_eq_right (le_of_not_ge wn)] at DW
        clear*-wn d
        omega
      ·rw[max_eq_left (le_of_not_ge x)] at lW
       by_cases wq:(ep<=(J-m))
       ·rw[min_eq_left wq] at DW
        by_cases B:(((4*m)+3)<=(((2*m)+a+2)-h))
        ·rw[max_eq_right B] at lO
         by_cases xl:((a+3)<=(((2*m)+a+2)-h))
         ·rw[max_eq_right xl] at lO
          by_cases xm:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right xm] at b
           by_cases xn:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right xn] at c
            clear*-c b d sU lO mD Cl Gh h9 h7 h6 h5 h4 h3 h2 h1
            omega
           ·rw[max_eq_left (le_of_not_ge xn)] at c
            clear*-c d lO Cl Gh h9 h8 h7 h6 h5 h4 h2 h1 h0
            omega
          ·rw[max_eq_left (le_of_not_ge xm)] at b
           by_cases xo:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right xo] at c
            clear*-c b d sU lO mD Cl Gh BO lW rR h9 h8 h7 h6 h5 h4 h3 h2 h1
            omega
           ·rw[max_eq_left (le_of_not_ge xo)] at c
            clear*-c b d lO mD Cl Gh BO lW rR h9 h8 h7 h6 h5 h4 h3 h2 h1
            omega
         ·rw[max_eq_left (le_of_not_ge xl)] at lO
          by_cases xp:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right xp] at b
           by_cases xq:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right xq] at c
            clear*-c b d sU lO mD Cl Gh h9 h7 h6 h5 h4 h3 h2 h1
            omega
           ·rw[max_eq_left (le_of_not_ge xq)] at c
            clear*-x c d lO Cl Gh h9 h8 h7 h6 h5 h4 h2 h1
            omega
          ·rw[max_eq_left (le_of_not_ge xp)] at b
           by_cases xr:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right xr] at c
            clear*-c b d sU lO mD Cl Gh BO lW rR h9 h8 h7 h6 h5 h4 h3 h2 h1
            omega
           ·rw[max_eq_left (le_of_not_ge xr)] at c
            clear*-c b d lO mD Cl Gh BO lW rR h9 h8 h7 h6 h5 h4 h3 h2 h1
            omega
        ·rw[max_eq_left (le_of_not_ge B)] at lO
         by_cases xs:((a+3)<=((4*m)+3))
         ·rw[max_eq_right xs] at lO
          by_cases xt:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right xt] at b
           by_cases wr:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right wr] at c
            clear*-c b d sU lO mD h9 h7 h6 h5 h4 h3 h0
            omega
           ·rw[max_eq_left (le_of_not_ge wr)] at c
            clear*-wr c b d lO mD Cl h9 h8 h7 h6 h5 h4 h3 h0
            omega
          ·rw[max_eq_left (le_of_not_ge xt)] at b
           clear*-B b mD Gh BO DW lW rR h8 h7 h6 h5 h4 h3 h2 h0
           omega
         ·rw[max_eq_left (le_of_not_ge xs)] at lO
          by_cases xu:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right xu] at b
           by_cases xv:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right xv] at c
            clear*-c b d sU lO mD Cl Gh h9 h7 h6 h5 h4 h3 h2 h1
            omega
           ·rw[max_eq_left (le_of_not_ge xv)] at c
            clear*-B x c d lO Cl Gh h9 h8 h7 h6 h5 h4 h2
            omega
          ·rw[max_eq_left (le_of_not_ge xu)] at b
           clear*-B b mD Gh BO DW lW rR h8 h7 h6 h5 h4 h3 h2 h0
           omega
       ·rw[min_eq_right (le_of_not_ge wq)] at DW
        clear*-wq d
        omega
     ·rw[max_eq_left (le_of_not_ge w)] at h7
      by_cases ws:(0<=(J-ep-a))
      ·rw[max_eq_right ws] at lW
       by_cases wt:(ep<=(J-m))
       ·rw[min_eq_left wt] at DW
        by_cases wu:(((4*m)+3)<=(((2*m)+a+2)-h))
        ·rw[max_eq_right wu] at lO
         clear*-wu ws f Gh h5 h4 h3 h2
         omega
        ·rw[max_eq_left (le_of_not_ge wu)] at lO
         by_cases wv:((a+3)<=((4*m)+3))
         ·rw[max_eq_right wv] at lO
          by_cases xw:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right xw] at b
           by_cases xx:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right xx] at c
            clear*-c b d sU lO mD h9 h7 h6 h5 h4 h3 h0
            omega
           ·rw[max_eq_left (le_of_not_ge xx)] at c
            clear*-c lO Cl Gh h9 h8 h7 h6 h5 h2 h1 h0
            omega
          ·rw[max_eq_left (le_of_not_ge xw)] at b
           clear*-wv w f b t Cl DW h9 h8 h7 h6 h5 h3
           omega
         ·rw[max_eq_left (le_of_not_ge wv)] at lO
          by_cases xy:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right xy] at b
           by_cases ww:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right ww] at c
            clear*-c b d sU lO mD Cl Gh h9 h7 h6 h5 h4 h3 h2 h1
            omega
           ·rw[max_eq_left (le_of_not_ge ww)] at c
            clear*-c lO Cl Gh h9 h8 h7 h6 h5 h4 h2 h1 h0
            omega
          ·rw[max_eq_left (le_of_not_ge xy)] at b
           by_cases wx:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right wx] at c
            clear*-c b sU lO Cl Gh DW h9 h8 h7 h6 h5 h4 h2 h1
            omega
           ·rw[max_eq_left (le_of_not_ge wx)] at c
            clear*-c b lO Cl Gh DW h9 h8 h7 h6 h5 h4 h2 h1
            omega
       ·rw[min_eq_right (le_of_not_ge wt)] at DW
        clear*-wt d
        omega
      ·rw[max_eq_left (le_of_not_ge ws)] at lW
       by_cases K:(ep<=(J-m))
       ·rw[min_eq_left K] at DW
        by_cases wy:(((4*m)+3)<=(((2*m)+a+2)-h))
        ·rw[max_eq_right wy] at lO
         by_cases wz:((a+3)<=(((2*m)+a+2)-h))
         ·rw[max_eq_right wz] at lO
          by_cases wA:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right wA] at b
           by_cases wB:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right wB] at c
            clear*-c b d sU lO mD Cl Gh h9 h7 h6 h5 h4 h3 h2 h1
            omega
           ·rw[max_eq_left (le_of_not_ge wB)] at c
            clear*-c lO Cl Gh h9 h8 h7 h6 h5 h4 h2 h1 h0
            omega
          ·rw[max_eq_left (le_of_not_ge wA)] at b
           by_cases wC:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right wC] at c
            clear*-c b sU lO Cl Gh DW h9 h8 h7 h6 h5 h4 h2 h1
            omega
           ·rw[max_eq_left (le_of_not_ge wC)] at c
            clear*-c lO Cl Gh h9 h8 h7 h6 h5 h4 h2 h1 h0
            omega
         ·rw[max_eq_left (le_of_not_ge wz)] at lO
          by_cases wD:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right wD] at b
           by_cases wE:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right wE] at c
            clear*-c b d sU lO mD Cl Gh h9 h7 h6 h5 h4 h3 h2 h1
            omega
           ·rw[max_eq_left (le_of_not_ge wE)] at c
            clear*-c lO Cl Gh h9 h8 h7 h6 h5 h4 h2 h1 h0
            omega
          ·rw[max_eq_left (le_of_not_ge wD)] at b
           by_cases wF:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right wF] at c
            clear*-c b sU lO Cl Gh DW h9 h8 h7 h6 h5 h4 h2 h1
            omega
           ·rw[max_eq_left (le_of_not_ge wF)] at c
            clear*-c b lO Cl Gh DW h9 h8 h7 h6 h5 h4 h2 h1
            omega
        ·rw[max_eq_left (le_of_not_ge wy)] at lO
         by_cases L:((a+3)<=((4*m)+3))
         ·rw[max_eq_right L] at lO
          by_cases wG:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right wG] at b
           by_cases wH:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right wH] at c
            clear*-c b d sU lO mD h9 h7 h6 h5 h4 h3 h0
            omega
           ·rw[max_eq_left (le_of_not_ge wH)] at c
            clear*-c lO Cl Gh h9 h8 h7 h6 h5 h2 h1 h0
            omega
          ·rw[max_eq_left (le_of_not_ge wG)] at b
           clear*-L w f b Cl DW h9 h8 h7 h6 h5 h3 h0
           omega
         ·rw[max_eq_left (le_of_not_ge L)] at lO
          by_cases wI:((-(zd+R))<=(-(C+T)))
          ·rw[max_eq_right wI] at b
           by_cases wJ:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right wJ] at c
            clear*-c b d sU lO mD Cl Gh h9 h7 h6 h5 h4 h3 h2 h1
            omega
           ·rw[max_eq_left (le_of_not_ge wJ)] at c
            clear*-c lO Cl Gh h9 h8 h7 h6 h5 h4 h2 h1 h0
            omega
          ·rw[max_eq_left (le_of_not_ge wI)] at b
           by_cases wK:((P-(4*zd))<=(-(zz+(4*T))))
           ·rw[max_eq_right wK] at c
            clear*-c b sU lO Cl Gh DW h9 h8 h7 h6 h5 h4 h2 h1
            omega
           ·rw[max_eq_left (le_of_not_ge wK)] at c
            clear*-c b lO Cl Gh DW h9 h8 h7 h6 h5 h4 h2 h1
            omega
       ·rw[min_eq_right (le_of_not_ge K)] at DW
        clear*-K d
        omega
  ·clear tV
   by_cases u:(g>0)
   ·rw[if_pos u] at Gh
    by_cases M:(C>0)
    ·rw[if_pos M] at Cl
     by_cases wL:(0<=((2*m)-J))
     ·rw[max_eq_right wL] at h7
      clear*-u t Cl Gh h9 h7 h6 h5 h4 h3 h2 h1 h0
      omega
     ·rw[max_eq_left (le_of_not_ge wL)] at h7
      clear*-t Cl Gh h9 h7 h6 h5 h4 h2 h1 h0
      omega
    ·rw[if_neg M] at Cl
     clear*-M u mD
     omega
   ·rw[if_neg u] at Gh
    by_cases N:(C>0)
    ·rw[if_pos N] at Cl
     clear*-N u mD
     omega
    ·rw[if_neg N] at Cl
     by_cases wM:(0<=((2*m)-J))
     ·rw[max_eq_right wM] at h7
      clear*-u t d Cl h9 h7 h6 h5 h4 h3 h0
      omega
     ·rw[max_eq_left (le_of_not_ge wM)] at h7
      clear*-t Cl Gh h9 h7 h6 h5 h4 h2 h1 h0
      omega
