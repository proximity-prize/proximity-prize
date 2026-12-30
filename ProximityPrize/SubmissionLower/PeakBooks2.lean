import ProximityPrize.SubmissionLower.FastQ0
import ProximityPrize.SubmissionLower.FastQ1
import ProximityPrize.SubmissionLower.FastQ2
import ProximityPrize.SubmissionLower.FastQ3
import ProximityPrize.SubmissionLower.FastQ4
import ProximityPrize.SubmissionLower.FastQ5
import ProximityPrize.SubmissionLower.FastQ6
import ProximityPrize.SubmissionLower.FastQ7
import ProximityPrize.SubmissionLower.FastQ8
import ProximityPrize.SubmissionLower.FastQ9
import ProximityPrize.SubmissionLower.PeakAxis5x2
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000
noncomputable section
namespace Iris71.Geo.Radial.Quintic.Catalog.Ridge
open Atlas71.Physical.Mixed.Numeric
theorem tail52000 : depthTail 52000 17068 = 54041066286024870 := by decide +kernel
theorem tally52000 : SecantCost.TallySums 52000 17068 10401 5072148616129788 15592132967219274876 75506329618180440553284 := ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩
theorem newDrift81 : drift 52000 17068 1977094433 364575 5 3001 1 10401 = 44245955742629572518038796917976 := part850_52000_10401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally81 : SecantCost.tally 52000 17068 1977094433 364575 6000 1 10401 = 3591519586982836384376186761992 := tally52000.calcTally (by decide) (by decide) (by decide +kernel)
def b81 : Wide.Book := ⟨PeakGrid.plan81,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,44245955742629572518038796917976,54041066286024870,45226921313833404947888768,3024,897879896745709096094046690498⟩
theorem c81 : b81.Checked := ⟨valid52000_38096,PeakGrid.audit81,newDrift81,tail52000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 897879896745709096094046690498 ≤ 3591519586982836384376186761992 by decide) newTally81.symm⟩
theorem newDrift82 : drift 52000 17068 1977094433 348859 5 3001 2 10401 = 42017166239744356231214612233440 := part850_52000_10401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally82 : SecantCost.tally 52000 17068 1977094433 348859 6000 2 10401 = 3405013897934968525783570870620 := tally52000.calcTally (by decide) (by decide) (by decide +kernel)
def b82 : Wide.Book := ⟨PeakGrid.plan82,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,42017166239744356231214612233440,54041066286024870,40947893172420108286530048,3024,851253474483742131445892717655⟩
theorem c82 : b82.Checked := ⟨valid52000_38096,PeakGrid.audit82,newDrift82,tail52000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 851253474483742131445892717655 ≤ 3405013897934968525783570870620 by decide) newTally82.symm⟩
theorem newDrift83 : drift 52000 17068 1977094433 385748 5 3001 3 10401 = 46217148318727513019429850378264 := part850_52000_10401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally83 : SecantCost.tally 52000 17068 1977094433 385748 6000 3 10401 = 3741115947817538665201357180668 := tally52000.calcTally (by decide) (by decide) (by decide +kernel)
def b83 : Wide.Book := ⟨PeakGrid.plan83,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,46217148318727513019429850378264,54041066286024870,47451635679566783125102816,3024,935278986954384666300339295167⟩
theorem c83 : b83.Checked := ⟨valid52000_38096,PeakGrid.audit83,newDrift83,tail52000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 935278986954384666300339295167 ≤ 3741115947817538665201357180668 by decide) newTally83.symm⟩
theorem newDrift84 : drift 52000 17068 1977094433 382108 5 3001 4 10401 = 45464147155784174372643229995360 := part850_52000_10401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally84 : SecantCost.tally 52000 17068 1977094433 382108 6000 4 10401 = 3674580053567198974348948816800 := tally52000.calcTally (by decide) (by decide) (by decide +kernel)
def b84 : Wide.Book := ⟨PeakGrid.plan84,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,45464147155784174372643229995360,54041066286024870,46558360502455350977960896,3024,918645013391799743587237204200⟩
theorem c84 : b84.Checked := ⟨valid52000_38096,PeakGrid.audit84,newDrift84,tail52000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 918645013391799743587237204200 ≤ 3674580053567198974348948816800 by decide) newTally84.symm⟩
theorem newDrift85 : drift 52000 17068 1977094433 378469 5 3001 5 10401 = 44711268201216120743879136737688 := part850_52000_10401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally85 : SecantCost.tally 52000 17068 1977094433 378469 6000 5 10401 = 3608054093880853779038751467136 := tally52000.calcTally (by decide) (by decide) (by decide +kernel)
def b85 : Wide.Book := ⟨PeakGrid.plan85,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,44711268201216120743879136737688,54041066286024870,45489721702124870099890240,3024,902013523470213444759687866784⟩
theorem c85 : b85.Checked := ⟨valid52000_38096,PeakGrid.audit85,newDrift85,tail52000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 902013523470213444759687866784 ≤ 3608054093880853779038751467136 by decide) newTally85.symm⟩
theorem newDrift86 : drift 52000 17068 1977094433 374831 5 3001 6 10401 = 43958511455023352133137570605248 := part850_52000_10401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally86 : SecantCost.tally 52000 17068 1977094433 374831 6000 6 10401 = 3541538068758503079270765131676 := tally52000.calcTally (by decide) (by decide) (by decide +kernel)
def b86 : Wide.Book := ⟨PeakGrid.plan86,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,43958511455023352133137570605248,54041066286024870,43554624985938965419793248,3024,885384517189625769817691282919⟩
theorem c86 : b86.Checked := ⟨valid52000_38096,PeakGrid.audit86,newDrift86,tail52000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 885384517189625769817691282919 ≤ 3541538068758503079270765131676 by decide) newTally86.symm⟩
theorem newDrift87 : drift 52000 17068 1977094433 371191 5 3001 7 10401 = 43205510292080013486350950222344 := part850_52000_10401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally87 : SecantCost.tally 52000 17068 1977094433 371191 6000 7 10401 = 3475002174508163388418356767808 := tally52000.calcTally (by decide) (by decide) (by decide +kernel)
def b87 : Wide.Book := ⟨PeakGrid.plan87,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,43205510292080013486350950222344,54041066286024870,42692861331230576500804200,3024,868750543627040847104589191952⟩
theorem c87 : b87.Checked := ⟨valid52000_38096,PeakGrid.audit87,newDrift87,tail52000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 868750543627040847104589191952 ≤ 3475002174508163388418356767808 by decide) newTally87.symm⟩
theorem newDrift88 : drift 52000 17068 1977094433 369372 5 3001 8 10401 = 42675050580530692658586224886912 := part850_52000_10401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally88 : SecantCost.tally 52000 17068 1977094433 369372 6000 8 10401 = 3426557121291800079932205269424 := tally52000.calcTally (by decide) (by decide) (by decide +kernel)
def b88 : Wide.Book := ⟨PeakGrid.plan88,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,42675050580530692658586224886912,54041066286024870,43210226268715582936832000,3024,856639280322950019983051317356⟩
theorem c88 : b88.Checked := ⟨valid52000_38096,PeakGrid.audit88,newDrift88,tail52000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 856639280322950019983051317356 ≤ 3426557121291800079932205269424 by decide) newTally88.symm⟩
theorem newDrift89 : drift 52000 17068 1977094433 367552 5 3001 9 10401 = 42144468660606086812798972426248 := part850_52000_10401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally89 : SecantCost.tally 52000 17068 1977094433 367552 6000 9 10401 = 3378102133511442275903842756836 := tally52000.calcTally (by decide) (by decide) (by decide +kernel)
def b89 : Wide.Book := ⟨PeakGrid.plan89,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,42144468660606086812798972426248,54041066286024870,43809304292486716302894000,3024,844525533377860568975960689209⟩
theorem c89 : b89.Checked := ⟨valid52000_38096,PeakGrid.audit89,newDrift89,tail52000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 844525533377860568975960689209 ≤ 3378102133511442275903842756836 by decide) newTally89.symm⟩
theorem newDrift90 : drift 52000 17068 1977094433 385919 5 3001 10 10401 = 44080907212560139787766797023968 := part850_52000_10401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally90 : SecantCost.tally 52000 17068 1977094433 385919 6000 10 10401 = 3530196189087965982489223980396 := tally52000.calcTally (by decide) (by decide) (by decide +kernel)
def b90 : Wide.Book := ⟨PeakGrid.plan90,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,44080907212560139787766797023968,54041066286024870,40553930909555415836552000,3024,882549047271991495622305995099⟩
theorem c90 : b90.Checked := ⟨valid52000_38096,PeakGrid.audit90,newDrift90,tail52000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 882549047271991495622305995099 ≤ 3530196189087965982489223980396 by decide) newTally90.symm⟩
theorem newDrift91 : drift 52000 17068 1977094433 324922 5 3001 11 10401 = 36318400268394022422891854709240 := part850_52000_10401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally91 : SecantCost.tally 52000 17068 1977094433 324922 6000 11 10401 = 2893843507805345477039673917700 := tally52000.calcTally (by decide) (by decide) (by decide +kernel)
def b91 : Wide.Book := ⟨PeakGrid.plan91,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,36318400268394022422891854709240,54041066286024870,32625925317182952826624048,3024,723460876951336369259918479425⟩
theorem c91 : b91.Checked := ⟨valid52000_38096,PeakGrid.audit91,newDrift91,tail52000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 723460876951336369259918479425 ≤ 2893843507805345477039673917700 by decide) newTally91.symm⟩
theorem newDrift92 : drift 52000 17068 1977094433 360959 5 3001 12 10401 = 40414260811634343855913982156400 := part850_52000_10401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally92 : SecantCost.tally 52000 17068 1977094433 360959 6000 12 10401 = 3221481309164605414493676125940 := tally52000.calcTally (by decide) (by decide) (by decide +kernel)
def b92 : Wide.Book := ⟨PeakGrid.plan92,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,40414260811634343855913982156400,54041066286024870,38706092577245471942154664,3024,805370327291151353623419031485⟩
theorem c92 : b92.Checked := ⟨valid52000_38096,PeakGrid.audit92,newDrift92,tail52000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 805370327291151353623419031485 ≤ 3221481309164605414493676125940 by decide) newTally92.symm⟩
theorem newDrift93 : drift 52000 17068 1977094433 378470 5 3001 13 10401 = 42246088994344421403598587555528 := part850_52000_10401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally93 : SecantCost.tally 52000 17068 1977094433 378470 6000 13 10401 = 3365071377961840936946429190876 := tally52000.calcTally (by decide) (by decide) (by decide +kernel)
def b93 : Wide.Book := ⟨PeakGrid.plan93,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,42246088994344421403598587555528,54041066286024870,46765036609879817777092502,3024,841267844490460234236607297719⟩
theorem c93 : b93.Checked := ⟨valid52000_38096,PeakGrid.audit93,newDrift93,tail52000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 841267844490460234236607297719 ≤ 3365071377961840936946429190876 by decide) newTally93.symm⟩
theorem newDrift94 : drift 52000 17068 1977094433 378470 5 3001 14 10401 = 41937926317438548358810703017104 := part850_52000_10401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally94 : SecantCost.tally 52000 17068 1977094433 378470 6000 14 10401 = 3334697296651465019742112529568 := tally52000.calcTally (by decide) (by decide) (by decide +kernel)
def b94 : Wide.Book := ⟨PeakGrid.plan94,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,41937926317438548358810703017104,54041066286024870,47636378383872610898854656,3024,833674324162866254935528132392⟩
theorem c94 : b94.Checked := ⟨valid52000_38096,PeakGrid.audit94,newDrift94,tail52000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 833674324162866254935528132392 ≤ 3334697296651465019742112529568 by decide) newTally94.symm⟩
theorem newDrift95 : drift 52000 17068 1977094433 326860 5 3001 15 10401 = 35322589392072895171397885255160 := part850_52000_10401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally95 : SecantCost.tally 52000 17068 1977094433 326860 6000 15 10401 = 2791600367585174169027352799820 := tally52000.calcTally (by decide) (by decide) (by decide +kernel)
def b95 : Wide.Book := ⟨PeakGrid.plan95,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,35322589392072895171397885255160,54041066286024870,36412627700905043157480762,3024,697900091896293542256838199955⟩
theorem c95 : b95.Checked := ⟨valid52000_38096,PeakGrid.audit95,newDrift95,tail52000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 697900091896293542256838199955 ≤ 2791600367585174169027352799820 by decide) newTally95.symm⟩
theorem newDrift96 : drift 52000 17068 1977094433 326860 5 3001 16 10401 = 35014426715167022126610000716736 := part850_52000_10401.calcDrift (by decide) (by decide) (by decide +kernel)
theorem newTally96 : SecantCost.tally 52000 17068 1977094433 326860 6000 16 10401 = 2761226286274798251823036138512 := tally52000.calcTally (by decide) (by decide) (by decide +kernel)
def b96 : Wide.Book := ⟨PeakGrid.plan96,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,35014426715167022126610000716736,54041066286024870,37290529770512659408020464,3024,690306571568699562955759034628⟩
theorem c96 : b96.Checked := ⟨valid52000_38096,PeakGrid.audit96,newDrift96,tail52000,by decide +kernel,by decide,le_of_le_of_eq (show 4 * 690306571568699562955759034628 ≤ 2761226286274798251823036138512 by decide) newTally96.symm⟩
theorem newDrift97 : drift 52000 17068 1977094433 178648 5 3001 17 10401 = 16593516320518057927031831293128 := part850_52000_10401.calcDrift (by decide) (by decide) (by decide +kernel)
def b97 : Uniform.Book := ⟨PeakGrid.plan97,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,16593516320518057927031831293128,54041066286024870,12756076261343401177440000⟩
theorem c97 : b97.Checked := ⟨valid52000_38096,PeakGrid.audit97,newDrift97,tail52000,by decide +kernel⟩
theorem newDrift98 : drift 52000 17068 1977094433 200861 5 3001 19 10401 = 18691805606912417171851094994696 := part850_52000_10401.calcDrift (by decide) (by decide) (by decide +kernel)
def b98 : Uniform.Book := ⟨PeakGrid.plan98,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,18691805606912417171851094994696,54041066286024870,14614600841494544072617648⟩
theorem c98 : b98.Checked := ⟨valid52000_38096,PeakGrid.audit98,newDrift98,tail52000,by decide +kernel⟩
theorem newDrift99 : drift 52000 17068 1977094433 189046 5 3001 21 9003 = 16632909371665820486338680751380 := part850_52000_9002.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b99 : Uniform.Book := ⟨PeakGrid.plan99,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,16632909371665820486338680751380,54041066286024870,14081247961934854739320320⟩
theorem c99 : b99.Checked := ⟨valid52000_38096,PeakGrid.audit99,newDrift99,tail52000,by decide +kernel⟩
theorem newDrift100 : drift 52000 17068 1977094433 181484 5 3001 25 7260 = 14533722535732763866168037580936 := peak850_52000_7259.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b100 : Uniform.Book := ⟨PeakGrid.plan100,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,14533722535732763866168037580936,54041066286024870,13949121482125491269857536⟩
theorem c100 : b100.Checked := ⟨valid52000_38096,PeakGrid.audit100,newDrift100,tail52000,by decide +kernel⟩
theorem newDrift101 : drift 52000 17068 1977094433 181484 5 3001 29 6259 = 13455821044178324749033805250360 := peak850_52000_6258.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b101 : Uniform.Book := ⟨PeakGrid.plan101,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,13455821044178324749033805250360,54041066286024870,16299502623278152916610816⟩
theorem c101 : b101.Checked := ⟨valid52000_38096,PeakGrid.audit101,newDrift101,tail52000,by decide +kernel⟩
theorem newDrift102 : drift 52000 17068 1977094433 190523 5 3001 33 5774 = 13495095572733750752189682032106 := part850_52000_5773.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b102 : Uniform.Book := ⟨PeakGrid.plan102,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,13495095572733750752189682032106,54041066286024870,24878054497549012674882560⟩
theorem c102 : b102.Checked := ⟨valid52000_38096,PeakGrid.audit102,newDrift102,tail52000,by decide +kernel⟩
theorem newDrift103 : drift 52000 17068 1977094433 194461 5 3001 41 4743 = 12195609584901056331178015968822 := part850_52000_4742.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b103 : Uniform.Book := ⟨PeakGrid.plan103,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,12195609584901056331178015968822,54041066286024870,28579093072446631093151232⟩
theorem c103 : b103.Checked := ⟨valid52000_38096,PeakGrid.audit103,newDrift103,tail52000,by decide +kernel⟩
theorem newDrift104 : drift 52000 17068 1977094433 214449 5 3001 49 4377 = 12747309881039626268414749675464 := peak850_52000_4376.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b104 : Uniform.Book := ⟨PeakGrid.plan104,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,12747309881039626268414749675464,54041066286024870,32434592774018802914232000⟩
theorem c104 : b104.Checked := ⟨valid52000_38096,PeakGrid.audit104,newDrift104,tail52000,by decide +kernel⟩
theorem newDrift105 : drift 52000 17068 1977094433 222318 5 3001 57 3901 = 12196097041007039666880382606260 := peak850_52000_3900.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b105 : Uniform.Book := ⟨PeakGrid.plan105,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,12196097041007039666880382606260,54041066286024870,37766714821229178232492800⟩
theorem c105 : b105.Checked := ⟨valid52000_38096,PeakGrid.audit105,newDrift105,tail52000,by decide +kernel⟩
theorem newDrift106 : drift 52000 17068 1977094433 234653 5 3001 65 3611 = 12171969746122276025162643996072 := peak850_52000_3610.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b106 : Uniform.Book := ⟨PeakGrid.plan106,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,12171969746122276025162643996072,54041066286024870,42233941531205800042262400⟩
theorem c106 : b106.Checked := ⟨valid52000_38096,PeakGrid.audit106,newDrift106,tail52000,by decide +kernel⟩
theorem newDrift107 : drift 52000 17068 1977094433 243160 5 3001 69 3525 = 12391038836780397970685101563420 := peak850_52000_3524.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b107 : Uniform.Book := ⟨PeakGrid.plan107,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,12391038836780397970685101563420,54041066286024870,42862612515752024929024000⟩
theorem c107 : b107.Checked := ⟨valid52000_38096,PeakGrid.audit107,newDrift107,tail52000,by decide +kernel⟩
theorem newDrift108 : drift 52000 17068 1977094433 251067 5 3001 73 3440 = 12564410252314106717944318713834 := peak850_52000_3439.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b108 : Uniform.Book := ⟨PeakGrid.plan108,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,12564410252314106717944318713834,54041066286024870,45550106533798006086643200⟩
theorem c108 : b108.Checked := ⟨valid52000_38096,PeakGrid.audit108,newDrift108,tail52000,by decide +kernel⟩
theorem newDrift109 : drift 52000 17068 1977094433 257175 5 3001 77 3340 = 12590203584247184082547058227488 := peak850_52000_3339.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b109 : Uniform.Book := ⟨PeakGrid.plan109,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,12590203584247184082547058227488,54041066286024870,46592911344677032661625600⟩
theorem c109 : b109.Checked := ⟨valid52000_38096,PeakGrid.audit109,newDrift109,tail52000,by decide +kernel⟩
theorem newDrift110 : drift 52000 17068 1977094433 271072 5 3001 79 3432 = 13542019803047598978014765512236 := part850_52000_3431.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b110 : Uniform.Book := ⟨PeakGrid.plan110,x52000_38096,2845,1977094433,3001,6000,1008,827,0,830,13542019803047598978014765512236,54041066286024870,44739327704799656191488000⟩
theorem c110 : b110.Checked := ⟨valid52000_38096,PeakGrid.audit110,newDrift110,tail52000,by decide +kernel⟩
theorem newDrift111 : drift 52000 17068 1977094433 263283 5 3001 81 3251 = 12626818846080685287518873541600 := peak850_52000_3250.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b111 : Uniform.Book := ⟨PeakGrid.plan111,x52000_38096,2845,1977094433,3001,6000,1008,827,0,980,12626818846080685287518873541600,54041066286024870,43159287071702404047648000⟩
theorem c111 : b111.Checked := ⟨valid52000_38096,PeakGrid.audit111,newDrift111,tail52000,by decide +kernel⟩
theorem newDrift112 : drift 52000 17068 1977094433 279599 5 3001 91 3073 = 12842913152810410962643176652800 := peak850_52000_3072.calcLast (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
def b112 : Uniform.Book := ⟨PeakGrid.plan112,x52000_38096,2845,1977094433,3001,6000,1008,827,0,980,12842913152810410962643176652800,54041066286024870,50421733167054809142105600⟩
theorem c112 : b112.Checked := ⟨valid52000_38096,PeakGrid.audit112,newDrift112,tail52000,by decide +kernel⟩
theorem col2_0 : PeakColumn7116 1008 1165 827 0 830 980 3001 6000 :=
  ⟨(Wide.Catalog.Row.extend 8 (Wide.Catalog.Row.extend 4 (Wide.Catalog.Row.extend 2 (Wide.Catalog.Row.extend 1 (Wide.Catalog.Row.single c81) (Wide.Catalog.Row.single c82)) (Wide.Catalog.Row.extend 3 (Wide.Catalog.Row.single c83) (Wide.Catalog.Row.single c84))) (Wide.Catalog.Row.extend 6 (Wide.Catalog.Row.extend 5 (Wide.Catalog.Row.single c85) (Wide.Catalog.Row.single c86)) (Wide.Catalog.Row.extend 7 (Wide.Catalog.Row.single c87) (Wide.Catalog.Row.single c88)))) (Wide.Catalog.Row.extend 12 (Wide.Catalog.Row.extend 10 (Wide.Catalog.Row.extend 9 (Wide.Catalog.Row.single c89) (Wide.Catalog.Row.single c90)) (Wide.Catalog.Row.extend 11 (Wide.Catalog.Row.single c91) (Wide.Catalog.Row.single c92))) (Wide.Catalog.Row.extend 14 (Wide.Catalog.Row.extend 13 (Wide.Catalog.Row.single c93) (Wide.Catalog.Row.single c94)) (Wide.Catalog.Row.extend 15 (Wide.Catalog.Row.single c95) (Wide.Catalog.Row.single c96))))),
   (Uniform.Catalog.Row.extend 48 (Uniform.Catalog.Row.extend 24 (Uniform.Catalog.Row.extend 18 (Uniform.Catalog.Row.single c97) (Uniform.Catalog.Row.extend 20 (Uniform.Catalog.Row.single c98) (Uniform.Catalog.Row.single c99))) (Uniform.Catalog.Row.extend 32 (Uniform.Catalog.Row.extend 28 (Uniform.Catalog.Row.single c100) (Uniform.Catalog.Row.single c101)) (Uniform.Catalog.Row.extend 40 (Uniform.Catalog.Row.single c102) (Uniform.Catalog.Row.single c103)))) (Uniform.Catalog.Row.extend 68 (Uniform.Catalog.Row.extend 56 (Uniform.Catalog.Row.single c104) (Uniform.Catalog.Row.extend 64 (Uniform.Catalog.Row.single c105) (Uniform.Catalog.Row.single c106))) (Uniform.Catalog.Row.extend 76 (Uniform.Catalog.Row.extend 72 (Uniform.Catalog.Row.single c107) (Uniform.Catalog.Row.single c108)) (Uniform.Catalog.Row.extend 78 (Uniform.Catalog.Row.single c109) (Uniform.Catalog.Row.single c110))))),
   (Uniform.Catalog.Row.extend 90 (Uniform.Catalog.Row.single c111) (Uniform.Catalog.Row.single c112))⟩
end Iris71.Geo.Radial.Quintic.Catalog.Ridge
end
