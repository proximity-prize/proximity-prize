import ProximityPrize.SubmissionBinaryLower.BetaKernel_j4_W_4_0
set_option Elab.async false

-- merged module BetaKernel_j4_W_6_0
section Merged_BetaKernel_j4_W_6_0
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j4_W.case6_0
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6_0 i = true → Holds x i
private def b0w : Weights := [(6,1124202069922588381903318008960),(7,633523822880496619951513408320),(16,1110495060842610155649566360640),(17,mw270),(18,108127065367243048412322164310),(22,mw271),(24,mw272),(27,323082622157486261159625856320),(28,mw272),(30,mw273)]
private def b0wq : List (ℤ × Form) := [(1124202069922588381903318008960,RowTable.r37.form),(633523822880496619951513408320,RowTable.r188.form),(1110495060842610155649566360640,RowTable.r16.form),(mw270,RowTable.r139.form),(108127065367243048412322164310,RowTable.r460.form),(mw271,RowTable.r98.form),(mw272,RowTable.r1134.form),(323082622157486261159625856320,RowTable.r454.form),(mw272,RowTable.r1285.form),(mw273,RowTable.r1839.form)]
private theorem b0w_scan_active6_0 : scanOk active6_0 rows.toList 0 b0w b0wq = true := by decide +kernel
private theorem b0w_valid_active6_0 : valid rows active6_0 b0w = true := (scan_valid_pairs rows active6_0 b0w b0wq b0w_scan_active6_0).1
private theorem b0wq_eq : pairs rows b0w = b0wq := (scan_valid_pairs rows active6_0 b0w b0wq b0w_scan_active6_0).2
private def b1w : Weights := [(32,260852303660150546216446566720),(34,1006195342100842693686580249920),(37,mw270),(39,mw272),(42,763905575225342629564486135680),(47,6787986793769868426724770240),(49,mw274),(52,mw275),(53,mw276),(60,mw277),(62,97131652248942337640788007808),(63,679660215971928903136271159040)]
private def b1wq : List (ℤ × Form) := [(260852303660150546216446566720,RowTable.r302.form),(1006195342100842693686580249920,RowTable.r203.form),(mw270,RowTable.r293.form),(mw272,RowTable.r147.form),(763905575225342629564486135680,RowTable.r1249.form),(6787986793769868426724770240,RowTable.r304.form),(mw274,RowTable.r1075.form),(mw275,RowTable.r41.form),(mw276,RowTable.r70.form),(mw277,RowTable.r104.form),(97131652248942337640788007808,RowTable.r1135.form),(679660215971928903136271159040,RowTable.r1102.form)]
private theorem b1w_scan_active6_0 : scanOk active6_0 rows.toList 0 b1w b1wq = true := by decide +kernel
private theorem b1w_valid_active6_0 : valid rows active6_0 b1w = true := (scan_valid_pairs rows active6_0 b1w b1wq b1w_scan_active6_0).1
private theorem b1wq_eq : pairs rows b1w = b1wq := (scan_valid_pairs rows active6_0 b1w b1wq b1w_scan_active6_0).2
private def b2w : Weights := [(69,mw278),(78,120596105800316335259750184960),(79,mw272),(86,mw278),(88,372671519220346073735066841600),(91,496865759303641922649922084800),(92,mw279),(93,mw279),(95,mw280)]
private def b2wq : List (ℤ × Form) := [(mw278,RowTable.r1054.form),(120596105800316335259750184960,RowTable.r115.form),(mw272,RowTable.r1074.form),(mw278,RowTable.r1049.form),(372671519220346073735066841600,RowTable.r1837.form),(496865759303641922649922084800,RowTable.r214.form),(mw279,RowTable.r380.form),(mw279,RowTable.r1046.form),(mw280,RowTable.r458.form)]
private theorem b2w_scan_active6_0 : scanOk active6_0 rows.toList 0 b2w b2wq = true := by decide +kernel
private theorem b2w_valid_active6_0 : valid rows active6_0 b2w = true := (scan_valid_pairs rows active6_0 b2w b2wq b2w_scan_active6_0).1
private theorem b2wq_eq : pairs rows b2w = b2wq := (scan_valid_pairs rows active6_0 b2w b2wq b2w_scan_active6_0).2
private def b3w : Weights := [(96,503625136934944997166866730240),(98,981356494084183523903609201280),(100,mw270),(101,mw279),(102,1279422670284093561299261784960),(103,mw272),(106,608684974863837450168542359680),(112,617742469850607203199655783680),(114,mw272),(117,900563638802197326866077459200),(118,mw281),(120,738338575650923538459405968640),(121,722859139120593113475252124800),(123,478303222518991440555569632320),(125,312110621367630666213308457600)]
private def b3wq : List (ℤ × Form) := [(503625136934944997166866730240,RowTable.r353.form),(981356494084183523903609201280,RowTable.r1129.form),(mw270,RowTable.r53.form),(mw279,RowTable.r1044.form),(1279422670284093561299261784960,RowTable.r471.form),(mw272,RowTable.r273.form),(608684974863837450168542359680,RowTable.r1250.form),(617742469850607203199655783680,RowTable.r404.form),(mw272,RowTable.r165.form),(900563638802197326866077459200,RowTable.r1283.form),(mw281,RowTable.r54.form),(738338575650923538459405968640,RowTable.r88.form),(722859139120593113475252124800,RowTable.r421.form),(478303222518991440555569632320,RowTable.r186.form),(312110621367630666213308457600,RowTable.r1104.form)]
private theorem b3w_scan_active6_0 : scanOk active6_0 rows.toList 0 b3w b3wq = true := by decide +kernel
private theorem b3w_valid_active6_0 : valid rows active6_0 b3w = true := (scan_valid_pairs rows active6_0 b3w b3wq b3w_scan_active6_0).1
private theorem b3wq_eq : pairs rows b3w = b3wq := (scan_valid_pairs rows active6_0 b3w b3wq b3w_scan_active6_0).2
private def b4w : Weights := [(130,383029031134628661907116545280),(132,113884679613060865317676140),(139,714316678162482816989045150400),(140,194753902009641395567038838400),(145,mw282),(146,mw283),(147,mw284),(148,60938293477164147231388110000),(151,29713190003197326029684275905),(153,mw285),(158,981356494084183523903609201280),(159,mw272)]
private def b4wq : List (ℤ × Form) := [(383029031134628661907116545280,RowTable.r441.form),(113884679613060865317676140,RowTable.r356.form),(714316678162482816989045150400,RowTable.r200.form),(194753902009641395567038838400,RowTable.r246.form),(mw282,RowTable.r1251.form),(mw283,RowTable.r60.form),(mw284,RowTable.r250.form),(60938293477164147231388110000,RowTable.r113.form),(29713190003197326029684275905,RowTable.r15.form),(mw285,RowTable.r212.form),(981356494084183523903609201280,RowTable.r29.form),(mw272,RowTable.r142.form)]
private theorem b4w_scan_active6_0 : scanOk active6_0 rows.toList 0 b4w b4wq = true := by decide +kernel
private theorem b4w_valid_active6_0 : valid rows active6_0 b4w = true := (scan_valid_pairs rows active6_0 b4w b4wq b4w_scan_active6_0).1
private theorem b4wq_eq : pairs rows b4w = b4wq := (scan_valid_pairs rows active6_0 b4w b4wq b4w_scan_active6_0).2
private def b5w : Weights := [(171,487398901063058360192598534480),(172,391211856262381924081794016080),(175,mw272),(180,112707687715880139026965613520),(184,mw286),(185,192501072129108565818025626960),(186,mw287),(190,863349766262437835686871442240),(191,957572577836571654767791363200)]
private def b5wq : List (ℤ × Form) := [(487398901063058360192598534480,RowTable.r80.form),(391211856262381924081794016080,RowTable.r274.form),(mw272,RowTable.r235.form),(112707687715880139026965613520,RowTable.r32.form),(mw286,RowTable.r306.form),(192501072129108565818025626960,RowTable.r251.form),(mw287,RowTable.r392.form),(863349766262437835686871442240,RowTable.r1284.form),(957572577836571654767791363200,RowTable.r234.form)]
private theorem b5w_scan_active6_0 : scanOk active6_0 rows.toList 0 b5w b5wq = true := by decide +kernel
private theorem b5w_valid_active6_0 : valid rows active6_0 b5w = true := (scan_valid_pairs rows active6_0 b5w b5wq b5w_scan_active6_0).1
private theorem b5wq_eq : pairs rows b5w = b5wq := (scan_valid_pairs rows active6_0 b5w b5wq b5w_scan_active6_0).2
private def b6w : Weights := [(194,608684974863837450168542359680),(195,mw282),(197,523685712351230829590972942160),(201,mw272),(202,mw288),(205,476833155563050526227823723160),(206,mw270),(207,223638431120391055037240549760),(210,mw274),(222,mw289),(223,mw284)]
private def b6wq : List (ℤ × Form) := [(608684974863837450168542359680,RowTable.r379.form),(mw282,RowTable.r255.form),(523685712351230829590972942160,RowTable.r57.form),(mw272,RowTable.r332.form),(mw288,RowTable.r184.form),(476833155563050526227823723160,RowTable.r447.form),(mw270,RowTable.r312.form),(223638431120391055037240549760,RowTable.r1084.form),(mw274,RowTable.r1089.form),(mw289,RowTable.r1163.form),(mw284,RowTable.r272.form)]
private theorem b6w_scan_active6_0 : scanOk active6_0 rows.toList 0 b6w b6wq = true := by decide +kernel
private theorem b6w_valid_active6_0 : valid rows active6_0 b6w = true := (scan_valid_pairs rows active6_0 b6w b6wq b6w_scan_active6_0).1
private theorem b6wq_eq : pairs rows b6w = b6wq := (scan_valid_pairs rows active6_0 b6w b6wq b6w_scan_active6_0).2
private def b7w : Weights := [(229,287275325309789837509957453440),(233,73149039904916193695196021120),(234,mw272),(240,745343038440692147470133683200),(242,531344623553278782521693852160),(245,mw273),(250,85014469336297643324692732950),(252,mw290),(255,527892119581851253131010617600)]
private def b7wq : List (ℤ × Form) := [(287275325309789837509957453440,RowTable.r112.form),(73149039904916193695196021120,RowTable.r111.form),(mw272,RowTable.r1072.form),(745343038440692147470133683200,RowTable.r1063.form),(531344623553278782521693852160,RowTable.r145.form),(mw273,RowTable.r303.form),(85014469336297643324692732950,RowTable.r103.form),(mw290,RowTable.r105.form),(527892119581851253131010617600,RowTable.r124.form)]
private theorem b7w_scan_active6_0 : scanOk active6_0 rows.toList 0 b7w b7wq = true := by decide +kernel
private theorem b7w_valid_active6_0 : valid rows active6_0 b7w = true := (scan_valid_pairs rows active6_0 b7w b7wq b7w_scan_active6_0).1
private theorem b7wq_eq : pairs rows b7w = b7wq := (scan_valid_pairs rows active6_0 b7w b7wq b7w_scan_active6_0).2
private def b8w : Weights := [(259,191514515567314330953558272640),(263,914373654687907444428810397440),(265,mw283),(267,mw272),(268,1149087093403885985721349635840),(269,mw288),(270,479938011565132922450695104240),(271,434724239776764734697243907200),(273,645898847403596941347748376640),(275,148315592418650120614577306880),(277,mw284),(278,192001799917705497813933124740),(279,1161415942462347873082524025920),(281,86727734472581848447673562600),(282,766058062269257323814233090560),(283,30990281326432480144790443200),(284,mw288),(285,mw276),(287,766058062269257323814233090560)]
private def b8wq : List (ℤ × Form) := [(191514515567314330953558272640,RowTable.r409.form),(914373654687907444428810397440,RowTable.r1105.form),(mw283,RowTable.r1282.form),(mw272,RowTable.r300.form),(1149087093403885985721349635840,RowTable.r439.form),(mw288,RowTable.r465.form),(479938011565132922450695104240,RowTable.r1048.form),(434724239776764734697243907200,RowTable.r202.form),(645898847403596941347748376640,RowTable.r1203.form),(148315592418650120614577306880,RowTable.r0.form),(mw284,RowTable.r360.form),(192001799917705497813933124740,RowTable.r396.form),(1161415942462347873082524025920,RowTable.r261.form),(86727734472581848447673562600,RowTable.r127.form),(766058062269257323814233090560,RowTable.r403.form),(30990281326432480144790443200,RowTable.r163.form),(mw288,RowTable.r1047.form),(mw276,RowTable.r221.form),(766058062269257323814233090560,RowTable.r79.form)]
private theorem b8w_scan_active6_0 : scanOk active6_0 rows.toList 0 b8w b8wq = true := by decide +kernel
private theorem b8w_valid_active6_0 : valid rows active6_0 b8w = true := (scan_valid_pairs rows active6_0 b8w b8wq b8w_scan_active6_0).1
private theorem b8wq_eq : pairs rows b8w = b8wq := (scan_valid_pairs rows active6_0 b8w b8wq b8w_scan_active6_0).2
private def b9w : Weights := [(289,mw280),(293,590122438079186968074189907200),(296,mw278),(297,mw275),(299,217450918858840894339123065600),(301,862708193700874978180500908040),(302,1316636542823853052478467801920),(303,mw278),(305,645898847403596941347748376640),(310,192001799917705497813933124740)]
private def b9wq : List (ℤ × Form) := [(mw280,RowTable.r94.form),(590122438079186968074189907200,RowTable.r1210.form),(mw278,RowTable.r198.form),(mw275,RowTable.r1127.form),(217450918858840894339123065600,RowTable.r412.form),(862708193700874978180500908040,RowTable.r389.form),(1316636542823853052478467801920,RowTable.r259.form),(mw278,RowTable.r1050.form),(645898847403596941347748376640,RowTable.r1061.form),(192001799917705497813933124740,RowTable.r204.form)]
private theorem b9w_scan_active6_0 : scanOk active6_0 rows.toList 0 b9w b9wq = true := by decide +kernel
private theorem b9w_valid_active6_0 : valid rows active6_0 b9w = true := (scan_valid_pairs rows active6_0 b9w b9wq b9w_scan_active6_0).1
private theorem b9wq_eq : pairs rows b9w = b9wq := (scan_valid_pairs rows active6_0 b9w b9wq b9w_scan_active6_0).2
private def b10w : Weights := [(325,mw287),(326,112707687715880139026965613520),(329,mw278),(333,mw290),(335,mw272),(337,191514515567314330953558272640),(339,mw272),(341,602408663631828762479923763520),(346,1689308062044199126213534643520),(348,mw279),(349,mw291),(350,1304262344843025513309973717056),(351,mw284)]
private def b10wq : List (ℤ × Form) := [(mw287,RowTable.r281.form),(112707687715880139026965613520,RowTable.r1288.form),(mw278,RowTable.r269.form),(mw290,RowTable.r446.form),(mw272,RowTable.r1077.form),(191514515567314330953558272640,RowTable.r448.form),(mw272,RowTable.r252.form),(602408663631828762479923763520,RowTable.r452.form),(1689308062044199126213534643520,RowTable.r1085.form),(mw279,RowTable.r122.form),(mw291,RowTable.r473.form),(1304262344843025513309973717056,RowTable.r1211.form),(mw284,RowTable.r287.form)]
private theorem b10w_scan_active6_0 : scanOk active6_0 rows.toList 0 b10w b10wq = true := by decide +kernel
private theorem b10w_valid_active6_0 : valid rows active6_0 b10w = true := (scan_valid_pairs rows active6_0 b10w b10wq b10w_scan_active6_0).1
private theorem b10wq_eq : pairs rows b10w = b10wq := (scan_valid_pairs rows active6_0 b10w b10wq b10w_scan_active6_0).2
private def b11w : Weights := [(353,mw279),(354,745343038440692147470133683200),(355,1118014557661038221205200524800),(356,708129165900932656290927666240),(357,44934332528206510630218010215),(358,217450918858840894339123065600),(360,574543546701942992860674817920),(363,546824060083609207505847696000),(366,mw272),(372,mw272)]
private def b11wq : List (ℤ × Form) := [(mw279,RowTable.r128.form),(745343038440692147470133683200,RowTable.r1205.form),(1118014557661038221205200524800,RowTable.r231.form),(708129165900932656290927666240,RowTable.r407.form),(44934332528206510630218010215,RowTable.r153.form),(217450918858840894339123065600,RowTable.r1838.form),(574543546701942992860674817920,RowTable.r110.form),(546824060083609207505847696000,RowTable.r191.form),(mw272,RowTable.r133.form),(mw272,RowTable.r257.form)]
private theorem b11w_scan_active6_0 : scanOk active6_0 rows.toList 0 b11w b11wq = true := by decide +kernel
private theorem b11w_valid_active6_0 : valid rows active6_0 b11w = true := (scan_valid_pairs rows active6_0 b11w b11wq b11w_scan_active6_0).1
private theorem b11wq_eq : pairs rows b11w = b11wq := (scan_valid_pairs rows active6_0 b11w b11wq b11w_scan_active6_0).2
private def b12w : Weights := [(385,mw278),(388,mw272),(389,143996410495547367796603219200),(391,788744423242001799347457184320),(392,900563638802197326866077459200),(394,527892119581851253131010617600),(396,mw272),(403,503625136934944997166866730240),(406,mw274),(408,234713438715978541292539238400),(413,234713438715978541292539238400),(414,113884679613060865317676140)]
private def b12wq : List (ℤ × Form) := [(mw278,RowTable.r268.form),(mw272,RowTable.r1071.form),(143996410495547367796603219200,RowTable.r143.form),(788744423242001799347457184320,RowTable.r249.form),(900563638802197326866077459200,RowTable.r107.form),(527892119581851253131010617600,RowTable.r1836.form),(mw272,RowTable.r23.form),(503625136934944997166866730240,RowTable.r1103.form),(mw274,RowTable.r321.form),(234713438715978541292539238400,RowTable.r222.form),(234713438715978541292539238400,RowTable.r43.form),(113884679613060865317676140,RowTable.r434.form)]
private theorem b12w_scan_active6_0 : scanOk active6_0 rows.toList 0 b12w b12wq = true := by decide +kernel
private theorem b12w_valid_active6_0 : valid rows active6_0 b12w = true := (scan_valid_pairs rows active6_0 b12w b12wq b12w_scan_active6_0).1
private theorem b12wq_eq : pairs rows b12w = b12wq := (scan_valid_pairs rows active6_0 b12w b12wq b12w_scan_active6_0).2
private def b13w : Weights := [(416,mw272),(417,722859139120593113475252124800),(419,869537278523987996384988926400),(420,574543546701942992860674817920),(421,mw272),(422,mw272),(425,mw285),(431,596309950340737128772307391360),(437,mw277),(442,1211004839525207685657965011200),(445,339830107985964451568135579520)]
private def b13wq : List (ℤ × Form) := [(mw272,RowTable.r276.form),(722859139120593113475252124800,RowTable.r463.form),(869537278523987996384988926400,RowTable.r482.form),(574543546701942992860674817920,RowTable.r370.form),(mw272,RowTable.r146.form),(mw272,RowTable.r238.form),(mw285,RowTable.r190.form),(596309950340737128772307391360,RowTable.r307.form),(mw277,RowTable.r228.form),(1211004839525207685657965011200,RowTable.r1840.form),(339830107985964451568135579520,RowTable.r47.form)]
private theorem b13w_scan_active6_0 : scanOk active6_0 rows.toList 0 b13w b13wq = true := by decide +kernel
private theorem b13w_valid_active6_0 : valid rows active6_0 b13w = true := (scan_valid_pairs rows active6_0 b13w b13wq b13w_scan_active6_0).1
private theorem b13wq_eq : pairs rows b13w = b13wq := (scan_valid_pairs rows active6_0 b13w b13wq b13w_scan_active6_0).2
private def b14w : Weights := [(450,mw272),(451,mw284),(455,mw278),(456,mw292),(458,676099821251394263452129073400),(461,mw290),(467,312110621367630666213308457600),(468,426227954283292872246097511040),(469,105631703298645366820502790720),(471,mw278),(472,mw272),(475,943965023603506978743400960320),(478,3371585909597196670589096250),(479,mw292)]
private def b14wq : List (ℤ × Form) := [(mw272,RowTable.r7.form),(mw284,RowTable.r22.form),(mw278,RowTable.r2.form),(mw292,RowTable.r187.form),(676099821251394263452129073400,RowTable.r436.form),(mw290,RowTable.r25.form),(312110621367630666213308457600,RowTable.r429.form),(426227954283292872246097511040,RowTable.r398.form),(105631703298645366820502790720,RowTable.r422.form),(mw278,RowTable.r1052.form),(mw272,RowTable.r84.form),(943965023603506978743400960320,RowTable.r438.form),(3371585909597196670589096250,RowTable.r410.form),(mw292,RowTable.r464.form)]
private theorem b14w_scan_active6_0 : scanOk active6_0 rows.toList 0 b14w b14wq = true := by decide +kernel
private theorem b14w_valid_active6_0 : valid rows active6_0 b14w = true := (scan_valid_pairs rows active6_0 b14w b14wq b14w_scan_active6_0).1
private theorem b14wq_eq : pairs rows b14w = b14wq := (scan_valid_pairs rows active6_0 b14w b14wq b14w_scan_active6_0).2
private def b15w : Weights := [(484,mw279),(485,mw276),(487,914373654687907444428810397440),(489,mw276),(490,mw285),(498,490678247042091761951804600640),(499,490678247042091761951804600640),(500,763905575225342629564486135680),(505,906751151063747487564194943360),(506,1534087461682693946817590867520),(509,193125661887571230037462823490),(510,268911698218966455874327491840)]
private def b15wq : List (ℤ × Form) := [(mw279,RowTable.r34.form),(mw276,RowTable.r320.form),(914373654687907444428810397440,RowTable.r138.form),(mw276,RowTable.r296.form),(mw285,RowTable.r334.form),(490678247042091761951804600640,RowTable.r1204.form),(490678247042091761951804600640,RowTable.r1062.form),(763905575225342629564486135680,RowTable.r327.form),(906751151063747487564194943360,RowTable.r425.form),(1534087461682693946817590867520,RowTable.r224.form),(193125661887571230037462823490,RowTable.r483.form),(268911698218966455874327491840,RowTable.r426.form)]
private theorem b15w_scan_active6_0 : scanOk active6_0 rows.toList 0 b15w b15wq = true := by decide +kernel
private theorem b15w_valid_active6_0 : valid rows active6_0 b15w = true := (scan_valid_pairs rows active6_0 b15w b15wq b15w_scan_active6_0).1
private theorem b15wq_eq : pairs rows b15w = b15wq := (scan_valid_pairs rows active6_0 b15w b15wq b15w_scan_active6_0).2
private def b16w : Weights := [(514,531344623553278782521693852160),(517,mw289),(520,mw278),(523,mw277),(524,mw279),(525,mw293),(530,mw279),(531,863349766262437835686871442240),(534,217074411224096739899398350720),(536,mw286),(537,372671519220346073735066841600),(539,mw284),(542,590122438079186968074189907200)]
private def b16wq : List (ℤ × Form) := [(531344623553278782521693852160,RowTable.r166.form),(mw289,RowTable.r461.form),(mw278,RowTable.r180.form),(mw277,RowTable.r225.form),(mw279,RowTable.r348.form),(mw293,RowTable.r415.form),(mw279,RowTable.r207.form),(863349766262437835686871442240,RowTable.r18.form),(217074411224096739899398350720,RowTable.r183.form),(mw286,RowTable.r1128.form),(372671519220346073735066841600,RowTable.r243.form),(mw284,RowTable.r215.form),(590122438079186968074189907200,RowTable.r69.form)]
private theorem b16w_scan_active6_0 : scanOk active6_0 rows.toList 0 b16w b16wq = true := by decide +kernel
private theorem b16w_valid_active6_0 : valid rows active6_0 b16w = true := (scan_valid_pairs rows active6_0 b16w b16wq b16w_scan_active6_0).1
private theorem b16wq_eq : pairs rows b16w = b16wq := (scan_valid_pairs rows active6_0 b16w b16wq b16w_scan_active6_0).2
private def b17w : Weights := [(544,mw292),(549,751530550702242308168251167360),(550,mw281),(553,mw278),(560,389507804019282791134077676800),(561,mw287),(564,mw272),(565,29713190003197326029684275905),(566,112503148712979669400518290528),(567,mw291),(570,mw272),(575,378859031481896234433184325760)]
private def b17wq : List (ℤ × Form) := [(mw292,RowTable.r30.form),(751530550702242308168251167360,RowTable.r354.form),(mw281,RowTable.r1162.form),(mw278,RowTable.r457.form),(389507804019282791134077676800,RowTable.r351.form),(mw287,RowTable.r333.form),(mw272,RowTable.r459.form),(29713190003197326029684275905,RowTable.r1073.form),(112503148712979669400518290528,RowTable.r1080.form),(mw291,RowTable.r1164.form),(mw272,RowTable.r181.form),(378859031481896234433184325760,RowTable.r1083.form)]
private theorem b17w_scan_active6_0 : scanOk active6_0 rows.toList 0 b17w b17wq = true := by decide +kernel
private theorem b17w_valid_active6_0 : valid rows active6_0 b17w = true := (scan_valid_pairs rows active6_0 b17w b17wq b17w_scan_active6_0).1
private theorem b17wq_eq : pairs rows b17w = b17wq := (scan_valid_pairs rows active6_0 b17w b17wq b17w_scan_active6_0).2
private def b18w : Weights := [(578,383029031134628661907116545280),(579,mw285),(583,mw279),(590,3746206566219107411765662500),(591,mw280),(593,mw294),(595,mw272),(599,mw295),(601,336953021343108177075899550720),(602,23400304695231032536853034240),(604,mw272)]
private def b18wq : List (ℤ × Form) := [(383029031134628661907116545280,RowTable.r470.form),(mw285,RowTable.r363.form),(mw279,RowTable.r350.form),(3746206566219107411765662500,RowTable.r485.form),(mw280,RowTable.r486.form),(mw294,RowTable.r5909.form),(mw272,RowTable.r5911.form),(mw295,RowTable.r491.form),(336953021343108177075899550720,RowTable.r5914.form),(23400304695231032536853034240,RowTable.r5915.form),(mw272,RowTable.r5917.form)]
private theorem b18w_scan_active6_0 : scanOk active6_0 rows.toList 0 b18w b18wq = true := by decide +kernel
private theorem b18w_valid_active6_0 : valid rows active6_0 b18w = true := (scan_valid_pairs rows active6_0 b18w b18wq b18w_scan_active6_0).1
private theorem b18wq_eq : pairs rows b18w = b18wq := (scan_valid_pairs rows active6_0 b18w b18wq b18w_scan_active6_0).2
private def b19w : Weights := [(608,mw296),(609,mw297),(610,389507804019282791134077676800),(612,-29969652529752859294125300000),(615,mw293),(617,mw293),(619,81357616734102428697118814400),(621,3746206566219107411765662500),(622,mw280),(624,mw294),(626,mw272),(630,mw295),(632,290152411952646112002193482240),(633,11700152347615516268426517120),(635,36539000364274686051397565760),(639,mw296)]
private def b19wq : List (ℤ × Form) := [(mw296,RowTable.r496.form),(mw297,RowTable.r497.form),(389507804019282791134077676800,RowTable.r5920.form),(-29969652529752859294125300000,RowTable.r5922.form),(mw293,RowTable.r5925.form),(mw293,RowTable.r5927.form),(81357616734102428697118814400,RowTable.r5929.form),(3746206566219107411765662500,RowTable.r5931.form),(mw280,RowTable.r5932.form),(mw294,RowTable.r5934.form),(mw272,RowTable.r5936.form),(mw295,RowTable.r5940.form),(290152411952646112002193482240,RowTable.r5942.form),(11700152347615516268426517120,RowTable.r5943.form),(36539000364274686051397565760,RowTable.r5945.form),(mw296,RowTable.r5949.form)]
private theorem b19w_scan_active6_0 : scanOk active6_0 rows.toList 0 b19w b19wq = true := by decide +kernel
private theorem b19w_valid_active6_0 : valid rows active6_0 b19w = true := (scan_valid_pairs rows active6_0 b19w b19wq b19w_scan_active6_0).1
private theorem b19wq_eq : pairs rows b19w = b19wq := (scan_valid_pairs rows active6_0 b19w b19wq b19w_scan_active6_0).2
private def b20w : Weights := [(640,mw297),(642,-97376951004820697783519419200),(643,-127346603534573557077644719200),(646,mw295),(648,143996410495547367796603219200),(649,mw298),(650,73078000728549372102795131520),(651,mw290),(653,193386397864580079913321713600),(654,863125992856882347670808640),(655,-245653471876469066522276236800),(658,23975722023802287435300240000),(660,5298634567260305523201353040),(662,mw295),(664,-266752107257415079465340448000),(666,11700152347615516268426517120),(668,36539000364274686051397565760),(670,766665529830887098221810000)]
private def b20wq : List (ℤ × Form) := [(mw297,RowTable.r5950.form),(-97376951004820697783519419200,RowTable.r5952.form),(-127346603534573557077644719200,RowTable.r5953.form),(mw295,RowTable.r5956.form),(143996410495547367796603219200,RowTable.r5958.form),(mw298,RowTable.r5959.form),(73078000728549372102795131520,RowTable.r5960.form),(mw290,RowTable.r5961.form),(193386397864580079913321713600,RowTable.r5963.form),(863125992856882347670808640,RowTable.r5964.form),(-245653471876469066522276236800,RowTable.r5965.form),(23975722023802287435300240000,RowTable.r5968.form),(5298634567260305523201353040,RowTable.r5970.form),(mw295,RowTable.r5971.form),(-266752107257415079465340448000,RowTable.r5973.form),(11700152347615516268426517120,RowTable.r5975.form),(36539000364274686051397565760,RowTable.r5977.form),(766665529830887098221810000,RowTable.r5979.form)]
private theorem b20w_scan_active6_0 : scanOk active6_0 rows.toList 0 b20w b20wq = true := by decide +kernel
private theorem b20w_valid_active6_0 : valid rows active6_0 b20w = true := (scan_valid_pairs rows active6_0 b20w b20wq b20w_scan_active6_0).1
private theorem b20wq_eq : pairs rows b20w = b20wq := (scan_valid_pairs rows active6_0 b20w b20wq b20w_scan_active6_0).2
private def b21w : Weights := [(672,mw296),(673,mw297),(674,-414041100973871178277175596800),(676,12266648477294193571548960000),(677,-17703004052458665722576340000),(678,1207175739534368671411890000),(680,178956219912462684520691553600),(681,44153659849209068525561288640),(682,-399724519158508027148497996800),(684,19314811832549898742590240000),(685,14206454262937280735380080000),(687,3973975925445229142401014780),(688,mw280),(690,-191024789245235554600944639960),(691,mw272),(694,49563811353705278700624421140),(695,mw299),(696,mw300),(697,mw301),(699,mw302),(700,mw272),(701,mw303)]
private def b21wq : List (ℤ × Form) := [(mw296,RowTable.r5980.form),(mw297,RowTable.r5981.form),(-414041100973871178277175596800,RowTable.r5982.form),(12266648477294193571548960000,RowTable.r5984.form),(-17703004052458665722576340000,RowTable.r5985.form),(1207175739534368671411890000,RowTable.r5986.form),(178956219912462684520691553600,RowTable.r5987.form),(44153659849209068525561288640,RowTable.r5988.form),(-399724519158508027148497996800,RowTable.r5989.form),(19314811832549898742590240000,RowTable.r5991.form),(14206454262937280735380080000,RowTable.r5992.form),(3973975925445229142401014780,RowTable.r520.form),(mw280,RowTable.r5994.form),(-191024789245235554600944639960,RowTable.r5996.form),(mw272,RowTable.r5997.form),(49563811353705278700624421140,RowTable.r6000.form),(mw299,RowTable.r6001.form),(mw300,RowTable.r527.form),(mw301,RowTable.r6002.form),(mw302,RowTable.r6004.form),(mw272,RowTable.r6005.form),(mw303,RowTable.r6006.form)]
private theorem b21w_scan_active6_0 : scanOk active6_0 rows.toList 0 b21w b21wq = true := by decide +kernel
private theorem b21w_valid_active6_0 : valid rows active6_0 b21w = true := (scan_valid_pairs rows active6_0 b21w b21wq b21w_scan_active6_0).1
private theorem b21wq_eq : pairs rows b21w = b21wq := (scan_valid_pairs rows active6_0 b21w b21wq b21w_scan_active6_0).2
private def b22w : Weights := [(705,mw299),(706,mw300),(707,mw301),(709,mw302),(710,mw272),(711,mw303),(713,mw299),(714,mw300),(715,mw301),(717,mw302),(718,mw272),(719,mw303),(722,mw304),(725,mw305),(727,109739432673343752242346105450),(728,3104856002082396222871381080),(729,mw304),(732,145076205976323056001096741120),(734,mw272)]
private def b22wq : List (ℤ × Form) := [(mw299,RowTable.r6010.form),(mw300,RowTable.r533.form),(mw301,RowTable.r6011.form),(mw302,RowTable.r6013.form),(mw272,RowTable.r6014.form),(mw303,RowTable.r6015.form),(mw299,RowTable.r6017.form),(mw300,RowTable.r539.form),(mw301,RowTable.r6018.form),(mw302,RowTable.r6020.form),(mw272,RowTable.r6021.form),(mw303,RowTable.r6022.form),(mw304,RowTable.r545.form),(mw305,RowTable.r6027.form),(109739432673343752242346105450,RowTable.r6029.form),(3104856002082396222871381080,RowTable.r6030.form),(mw304,RowTable.r552.form),(145076205976323056001096741120,RowTable.r6033.form),(mw272,RowTable.r6035.form)]
private theorem b22w_scan_active6_0 : scanOk active6_0 rows.toList 0 b22w b22wq = true := by decide +kernel
private theorem b22w_valid_active6_0 : valid rows active6_0 b22w = true := (scan_valid_pairs rows active6_0 b22w b22wq b22w_scan_active6_0).1
private theorem b22wq_eq : pairs rows b22w = b22wq := (scan_valid_pairs rows active6_0 b22w b22wq b22w_scan_active6_0).2
private def b23w : Weights := [(737,mw304),(740,mw306),(743,mw304),(746,mw306),(748,24969826498085497093960188840),(749,120351242639276947083443368620),(752,-60175621319638473541721684310),(754,109739432673343752242346105450),(755,12172118875602587222939927400),(756,mw304),(760,-72538102988161528000548370560),(762,97376951004820697783519419200),(766,29339179839497317661567404800),(767,103496976048822377968856058240)]
private def b23wq : List (ℤ × Form) := [(mw304,RowTable.r559.form),(mw306,RowTable.r6040.form),(mw304,RowTable.r566.form),(mw306,RowTable.r6045.form),(24969826498085497093960188840,RowTable.r572.form),(120351242639276947083443368620,RowTable.r6047.form),(-60175621319638473541721684310,RowTable.r6050.form),(109739432673343752242346105450,RowTable.r6052.form),(12172118875602587222939927400,RowTable.r6053.form),(mw304,RowTable.r578.form),(-72538102988161528000548370560,RowTable.r6057.form),(97376951004820697783519419200,RowTable.r6059.form),(29339179839497317661567404800,RowTable.r6062.form),(103496976048822377968856058240,RowTable.r6063.form)]
private theorem b23w_scan_active6_0 : scanOk active6_0 rows.toList 0 b23w b23wq = true := by decide +kernel
private theorem b23w_valid_active6_0 : valid rows active6_0 b23w = true := (scan_valid_pairs rows active6_0 b23w b23wq b23w_scan_active6_0).1
private theorem b23wq_eq : pairs rows b23w = b23wq := (scan_valid_pairs rows active6_0 b23w b23wq b23w_scan_active6_0).2
private def b24w : Weights := [(769,-273412030041804603752923848000),(772,mw304),(777,mw306),(778,14136243262940167536863404800),(779,61257054139407392659741420800),(780,mw307),(781,mw308),(783,mw309),(787,mw271),(788,mw310),(791,mw272),(795,mw271),(796,mw310),(798,mw272),(799,mw276)]
private def b24wq : List (ℤ × Form) := [(-273412030041804603752923848000,RowTable.r6065.form),(mw304,RowTable.r591.form),(mw306,RowTable.r6071.form),(14136243262940167536863404800,RowTable.r6072.form),(61257054139407392659741420800,RowTable.r6073.form),(mw307,RowTable.r6074.form),(mw308,RowTable.r6075.form),(mw309,RowTable.r6077.form),(mw271,RowTable.r6081.form),(mw310,RowTable.r6082.form),(mw272,RowTable.r6085.form),(mw271,RowTable.r6089.form),(mw310,RowTable.r6090.form),(mw272,RowTable.r6092.form),(mw276,RowTable.r6093.form)]
private theorem b24w_scan_active6_0 : scanOk active6_0 rows.toList 0 b24w b24wq = true := by decide +kernel
private theorem b24w_valid_active6_0 : valid rows active6_0 b24w = true := (scan_valid_pairs rows active6_0 b24w b24wq b24w_scan_active6_0).1
private theorem b24wq_eq : pairs rows b24w = b24wq := (scan_valid_pairs rows active6_0 b24w b24wq b24w_scan_active6_0).2
private def b25w : Weights := [(803,mw271),(804,mw310),(806,mw311),(807,mw239),(809,6743171819194393341178192500),(811,188027823992260268671532109960),(812,mw294),(813,mw312),(814,mw313),(818,mw271),(819,mw314),(820,mw298),(821,mw311),(824,mw315),(825,mw316),(826,23112596030945405087629431360),(827,-92030364993512787685447465680),(828,mw317),(829,7460889497925437741903430240),(830,mw308)]
private def b25wq : List (ℤ × Form) := [(mw271,RowTable.r6097.form),(mw310,RowTable.r6098.form),(mw311,RowTable.r6100.form),(mw239,RowTable.r6101.form),(6743171819194393341178192500,RowTable.r6103.form),(188027823992260268671532109960,RowTable.r6105.form),(mw294,RowTable.r6106.form),(mw312,RowTable.r6107.form),(mw313,RowTable.r6108.form),(mw271,RowTable.r6112.form),(mw314,RowTable.r6113.form),(mw298,RowTable.r6114.form),(mw311,RowTable.r6115.form),(mw315,RowTable.r6118.form),(mw316,RowTable.r6119.form),(23112596030945405087629431360,RowTable.r6120.form),(-92030364993512787685447465680,RowTable.r6121.form),(mw317,RowTable.r6122.form),(7460889497925437741903430240,RowTable.r6123.form),(mw308,RowTable.r6124.form)]
private theorem b25w_scan_active6_0 : scanOk active6_0 rows.toList 0 b25w b25wq = true := by decide +kernel
private theorem b25w_valid_active6_0 : valid rows active6_0 b25w = true := (scan_valid_pairs rows active6_0 b25w b25wq b25w_scan_active6_0).1
private theorem b25wq_eq : pairs rows b25w = b25wq := (scan_valid_pairs rows active6_0 b25w b25wq b25w_scan_active6_0).2
private def b26w : Weights := [(834,mw318),(836,mw272),(837,mw307),(838,mw308),(842,mw309),(845,mw307),(846,mw308),(850,mw309),(854,28194561110286904754008071120),(856,117875749340319360905748618840),(858,mw305),(859,55301279333100317295008457045),(860,mw307),(861,mw308)]
private def b26wq : List (ℤ × Form) := [(mw318,RowTable.r6128.form),(mw272,RowTable.r6130.form),(mw307,RowTable.r6131.form),(mw308,RowTable.r6132.form),(mw309,RowTable.r6136.form),(mw307,RowTable.r6138.form),(mw308,RowTable.r6139.form),(mw309,RowTable.r6143.form),(28194561110286904754008071120,RowTable.r6147.form),(117875749340319360905748618840,RowTable.r6149.form),(mw305,RowTable.r6151.form),(55301279333100317295008457045,RowTable.r6152.form),(mw307,RowTable.r6153.form),(mw308,RowTable.r6154.form)]
private theorem b26w_scan_active6_0 : scanOk active6_0 rows.toList 0 b26w b26wq = true := by decide +kernel
private theorem b26w_valid_active6_0 : valid rows active6_0 b26w = true := (scan_valid_pairs rows active6_0 b26w b26wq b26w_scan_active6_0).1
private theorem b26wq_eq : pairs rows b26w = b26wq := (scan_valid_pairs rows active6_0 b26w b26wq b26w_scan_active6_0).2
private def b27w : Weights := [(866,mw309),(867,mw307),(869,mw319),(870,mw320),(872,mw321),(874,mw290),(877,mw271),(878,mw322),(881,mw272),(882,4040066482021340303500553040),(885,175964039860617084377003539200),(886,mw323),(887,66106540390793695957828460160),(889,16689619664736869985408368640),(890,mw290),(893,mw271),(894,mw322),(895,mw276)]
private def b27wq : List (ℤ × Form) := [(mw309,RowTable.r6159.form),(mw307,RowTable.r6160.form),(mw319,RowTable.r6162.form),(mw320,RowTable.r6163.form),(mw321,RowTable.r6165.form),(mw290,RowTable.r6167.form),(mw271,RowTable.r6170.form),(mw322,RowTable.r6171.form),(mw272,RowTable.r6174.form),(4040066482021340303500553040,RowTable.r6175.form),(175964039860617084377003539200,RowTable.r6178.form),(mw323,RowTable.r6179.form),(66106540390793695957828460160,RowTable.r6180.form),(16689619664736869985408368640,RowTable.r6182.form),(mw290,RowTable.r6183.form),(mw271,RowTable.r6186.form),(mw322,RowTable.r6187.form),(mw276,RowTable.r6188.form)]
private theorem b27w_scan_active6_0 : scanOk active6_0 rows.toList 0 b27w b27wq = true := by decide +kernel
private theorem b27w_valid_active6_0 : valid rows active6_0 b27w = true := (scan_valid_pairs rows active6_0 b27w b27wq b27w_scan_active6_0).1
private theorem b27wq_eq : pairs rows b27w = b27wq := (scan_valid_pairs rows active6_0 b27w b27wq b27w_scan_active6_0).2
private def b28w : Weights := [(896,mw272),(898,mw290),(901,mw271),(902,mw322),(905,mw272),(906,mw324),(908,21882324751489562602618237680),(909,110090705143973250680134416720),(912,109751164450710531846612802560),(913,82909340286618138887744033520),(914,649987487621663587714478160),(916,mw315),(917,mw316),(918,mw325),(920,12712796228998787684197780800),(921,-18335763791825174544516030000),(923,56926059995279702710579532800),(924,36241819809806815723187177600),(925,mw326),(926,mw308)]
private def b28wq : List (ℤ × Form) := [(mw272,RowTable.r6189.form),(mw290,RowTable.r6191.form),(mw271,RowTable.r6194.form),(mw322,RowTable.r6195.form),(mw272,RowTable.r6198.form),(mw324,RowTable.r6199.form),(21882324751489562602618237680,RowTable.r6201.form),(110090705143973250680134416720,RowTable.r6202.form),(109751164450710531846612802560,RowTable.r6205.form),(82909340286618138887744033520,RowTable.r6206.form),(649987487621663587714478160,RowTable.r6207.form),(mw315,RowTable.r6209.form),(mw316,RowTable.r6210.form),(mw325,RowTable.r6211.form),(12712796228998787684197780800,RowTable.r6213.form),(-18335763791825174544516030000,RowTable.r6214.form),(56926059995279702710579532800,RowTable.r6216.form),(36241819809806815723187177600,RowTable.r6217.form),(mw326,RowTable.r6218.form),(mw308,RowTable.r3180.form)]
private theorem b28w_scan_active6_0 : scanOk active6_0 rows.toList 0 b28w b28wq = true := by decide +kernel
private theorem b28w_valid_active6_0 : valid rows active6_0 b28w = true := (scan_valid_pairs rows active6_0 b28w b28wq b28w_scan_active6_0).1
private theorem b28wq_eq : pairs rows b28w = b28wq := (scan_valid_pairs rows active6_0 b28w b28wq b28w_scan_active6_0).2
private def b29w : Weights := [(928,mw309),(932,mw271),(933,mw310),(936,mw272),(940,mw271),(941,mw310),(943,mw272),(944,mw276),(948,mw271),(949,mw310),(951,mw311),(952,mw239),(956,191399409901857465342121206210),(957,mw294),(958,mw312),(959,mw313)]
private def b29wq : List (ℤ × Form) := [(mw309,RowTable.r6220.form),(mw271,RowTable.r6223.form),(mw310,RowTable.r6224.form),(mw272,RowTable.r6227.form),(mw271,RowTable.r6230.form),(mw310,RowTable.r6231.form),(mw272,RowTable.r6233.form),(mw276,RowTable.r6234.form),(mw271,RowTable.r6237.form),(mw310,RowTable.r6238.form),(mw311,RowTable.r6240.form),(mw239,RowTable.r6241.form),(191399409901857465342121206210,RowTable.r6244.form),(mw294,RowTable.r6245.form),(mw312,RowTable.r6246.form),(mw313,RowTable.r6247.form)]
private theorem b29w_scan_active6_0 : scanOk active6_0 rows.toList 0 b29w b29wq = true := by decide +kernel
private theorem b29w_valid_active6_0 : valid rows active6_0 b29w = true := (scan_valid_pairs rows active6_0 b29w b29wq b29w_scan_active6_0).1
private theorem b29wq_eq : pairs rows b29w = b29wq := (scan_valid_pairs rows active6_0 b29w b29wq b29w_scan_active6_0).2
private def b30w : Weights := [(963,mw271),(964,mw314),(965,mw298),(966,mw311),(969,mw315),(970,mw316),(971,60370868055934159762086004320),(972,-82715796987265599016833322440),(973,-113764357008089561245547133240),(975,217003372047729918306997461120),(977,23471343871597854129253923840),(979,mw318),(981,mw272),(982,mw326),(983,mw308),(987,mw309),(990,mw326),(991,mw308)]
private def b30wq : List (ℤ × Form) := [(mw271,RowTable.r6250.form),(mw314,RowTable.r6251.form),(mw298,RowTable.r6252.form),(mw311,RowTable.r6253.form),(mw315,RowTable.r6255.form),(mw316,RowTable.r6256.form),(60370868055934159762086004320,RowTable.r6257.form),(-82715796987265599016833322440,RowTable.r6258.form),(-113764357008089561245547133240,RowTable.r6259.form),(217003372047729918306997461120,RowTable.r3235.form),(23471343871597854129253923840,RowTable.r6262.form),(mw318,RowTable.r6263.form),(mw272,RowTable.r6265.form),(mw326,RowTable.r6266.form),(mw308,RowTable.r3243.form),(mw309,RowTable.r6269.form),(mw326,RowTable.r6271.form),(mw308,RowTable.r3251.form)]
private theorem b30w_scan_active6_0 : scanOk active6_0 rows.toList 0 b30w b30wq = true := by decide +kernel
private theorem b30w_valid_active6_0 : valid rows active6_0 b30w = true := (scan_valid_pairs rows active6_0 b30w b30wq b30w_scan_active6_0).1
private theorem b30wq_eq : pairs rows b30w = b30wq := (scan_valid_pairs rows active6_0 b30w b30wq b30w_scan_active6_0).2
private def b31w : Weights := [(995,mw309),(999,154580026788359980318216379310),(1001,54683016501282823123644464745),(1003,mw305),(1004,55301279333100317295008457045),(1005,mw326),(1006,mw308),(1011,mw309),(1012,22112275628730098539634404680),(1014,mw319),(1015,mw320),(1017,mw321),(1019,mw290),(1022,mw271),(1023,mw322)]
private def b31wq : List (ℤ × Form) := [(mw309,RowTable.r6274.form),(154580026788359980318216379310,RowTable.r3258.form),(54683016501282823123644464745,RowTable.r6279.form),(mw305,RowTable.r6280.form),(55301279333100317295008457045,RowTable.r6281.form),(mw326,RowTable.r6282.form),(mw308,RowTable.r3266.form),(mw309,RowTable.r6287.form),(22112275628730098539634404680,RowTable.r6288.form),(mw319,RowTable.r6289.form),(mw320,RowTable.r6290.form),(mw321,RowTable.r6292.form),(mw290,RowTable.r6294.form),(mw271,RowTable.r6296.form),(mw322,RowTable.r3286.form)]
private theorem b31w_scan_active6_0 : scanOk active6_0 rows.toList 0 b31w b31wq = true := by decide +kernel
private theorem b31w_valid_active6_0 : valid rows active6_0 b31w = true := (scan_valid_pairs rows active6_0 b31w b31wq b31w_scan_active6_0).1
private theorem b31wq_eq : pairs rows b31w = b31wq := (scan_valid_pairs rows active6_0 b31w b31wq b31w_scan_active6_0).2
private def b32w : Weights := [(1026,mw272),(1028,144831342815283667824789924780),(1030,79409811317094639160476922680),(1031,-79409811317094639160476922680),(1032,90750105836926974799897683420),(1034,40323168490364813751602453640),(1036,95153646781965328258847827500),(1038,129087507350412978726419019960),(1039,-178765203383731318292361117240),(1040,65911257820267805016926634780),(1041,40323168490364813751602453640),(1042,-15484320473705643968631405000),(1043,mw290),(1046,mw271),(1047,mw322),(1050,mw272),(1051,10083777770328335970390060112),(1053,21677785748589092976170914688),(1054,110295244146873720306581739712)]
private def b32wq : List (ℤ × Form) := [(mw272,RowTable.r6299.form),(144831342815283667824789924780,RowTable.r3292.form),(79409811317094639160476922680,RowTable.r6302.form),(-79409811317094639160476922680,RowTable.r3295.form),(90750105836926974799897683420,RowTable.r6303.form),(40323168490364813751602453640,RowTable.r6305.form),(95153646781965328258847827500,RowTable.r3301.form),(129087507350412978726419019960,RowTable.r6308.form),(-178765203383731318292361117240,RowTable.r3304.form),(65911257820267805016926634780,RowTable.r6309.form),(40323168490364813751602453640,RowTable.r6310.form),(-15484320473705643968631405000,RowTable.r6311.form),(mw290,RowTable.r6312.form),(mw271,RowTable.r6314.form),(mw322,RowTable.r3312.form),(mw272,RowTable.r6317.form),(10083777770328335970390060112,RowTable.r6318.form),(21677785748589092976170914688,RowTable.r6319.form),(110295244146873720306581739712,RowTable.r6320.form)]
private theorem b32w_scan_active6_0 : scanOk active6_0 rows.toList 0 b32w b32wq = true := by decide +kernel
private theorem b32w_valid_active6_0 : valid rows active6_0 b32w = true := (scan_valid_pairs rows active6_0 b32w b32wq b32w_scan_active6_0).1
private theorem b32wq_eq : pairs rows b32w = b32wq := (scan_valid_pairs rows active6_0 b32w b32wq b32w_scan_active6_0).2
private def b33w : Weights := [(1057,109342086444909592593718156576),(1058,83113879289518608514191356512),(1059,mw290),(1061,mw315),(1062,mw316),(1063,mw325),(1065,12419424008329584891485524320),(1066,-18629136012494377337228286480),(1067,10472765025791147979422490240),(1068,58671520832911560707149947840),(1069,24023593946383809747194272320),(1070,mw307),(1071,mw308),(1073,mw309),(1077,mw271),(1078,mw310),(1081,mw272),(1085,mw271),(1086,mw310)]
private def b33wq : List (ℤ × Form) := [(109342086444909592593718156576,RowTable.r6322.form),(83113879289518608514191356512,RowTable.r6323.form),(mw290,RowTable.r6324.form),(mw315,RowTable.r6325.form),(mw316,RowTable.r6326.form),(mw325,RowTable.r3330.form),(12419424008329584891485524320,RowTable.r6328.form),(-18629136012494377337228286480,RowTable.r6329.form),(10472765025791147979422490240,RowTable.r6330.form),(58671520832911560707149947840,RowTable.r6331.form),(24023593946383809747194272320,RowTable.r6332.form),(mw307,RowTable.r6333.form),(mw308,RowTable.r6334.form),(mw309,RowTable.r6336.form),(mw271,RowTable.r6340.form),(mw310,RowTable.r6341.form),(mw272,RowTable.r6344.form),(mw271,RowTable.r6348.form),(mw310,RowTable.r6349.form)]
private theorem b33w_scan_active6_0 : scanOk active6_0 rows.toList 0 b33w b33wq = true := by decide +kernel
private theorem b33w_valid_active6_0 : valid rows active6_0 b33w = true := (scan_valid_pairs rows active6_0 b33w b33wq b33w_scan_active6_0).1
private theorem b33wq_eq : pairs rows b33w = b33wq := (scan_valid_pairs rows active6_0 b33w b33wq b33w_scan_active6_0).2
private def b34w : Weights := [(1088,mw272),(1089,mw276),(1093,mw271),(1094,mw310),(1096,mw311),(1097,mw239),(1099,6743171819194393341178192500),(1101,188027823992260268671532109960),(1102,mw294),(1103,mw312),(1104,mw313),(1108,mw271),(1109,mw314),(1110,mw298),(1111,mw311),(1114,mw315),(1115,mw316),(1116,23112596030945405087629431360),(1117,-92030364993512787685447465680),(1118,mw317),(1119,10565745500007833964774811320)]
private def b34wq : List (ℤ × Form) := [(mw272,RowTable.r6351.form),(mw276,RowTable.r6352.form),(mw271,RowTable.r6356.form),(mw310,RowTable.r6357.form),(mw311,RowTable.r6359.form),(mw239,RowTable.r6360.form),(6743171819194393341178192500,RowTable.r6362.form),(188027823992260268671532109960,RowTable.r6364.form),(mw294,RowTable.r6365.form),(mw312,RowTable.r6366.form),(mw313,RowTable.r6367.form),(mw271,RowTable.r6371.form),(mw314,RowTable.r6372.form),(mw298,RowTable.r6373.form),(mw311,RowTable.r6374.form),(mw315,RowTable.r6377.form),(mw316,RowTable.r6378.form),(23112596030945405087629431360,RowTable.r6379.form),(-92030364993512787685447465680,RowTable.r6380.form),(mw317,RowTable.r6381.form),(10565745500007833964774811320,RowTable.r6382.form)]
private theorem b34w_scan_active6_0 : scanOk active6_0 rows.toList 0 b34w b34wq = true := by decide +kernel
private theorem b34w_valid_active6_0 : valid rows active6_0 b34w = true := (scan_valid_pairs rows active6_0 b34w b34wq b34w_scan_active6_0).1
private theorem b34wq_eq : pairs rows b34w = b34wq := (scan_valid_pairs rows active6_0 b34w b34wq b34w_scan_active6_0).2
private def b35w : Weights := [(1120,mw308),(1124,mw318),(1126,mw272),(1127,mw307),(1128,mw308),(1132,mw309),(1135,mw307),(1136,mw308),(1140,mw309),(1143,mw324),(1144,239340326551832385118227730560),(1146,12302866619546620723638789120),(1148,61027015535128576285125795840),(1149,54875582225355265923306401280),(1150,mw307),(1151,mw308)]
private def b35wq : List (ℤ × Form) := [(mw308,RowTable.r6383.form),(mw318,RowTable.r6387.form),(mw272,RowTable.r6389.form),(mw307,RowTable.r6390.form),(mw308,RowTable.r6391.form),(mw309,RowTable.r6395.form),(mw307,RowTable.r6397.form),(mw308,RowTable.r6398.form),(mw309,RowTable.r6402.form),(mw324,RowTable.r6405.form),(239340326551832385118227730560,RowTable.r6406.form),(12302866619546620723638789120,RowTable.r6408.form),(61027015535128576285125795840,RowTable.r6410.form),(54875582225355265923306401280,RowTable.r6411.form),(mw307,RowTable.r6412.form),(mw308,RowTable.r6413.form)]
private theorem b35w_scan_active6_0 : scanOk active6_0 rows.toList 0 b35w b35wq = true := by decide +kernel
private theorem b35w_valid_active6_0 : valid rows active6_0 b35w = true := (scan_valid_pairs rows active6_0 b35w b35wq b35w_scan_active6_0).1
private theorem b35wq_eq : pairs rows b35w = b35wq := (scan_valid_pairs rows active6_0 b35w b35wq b35w_scan_active6_0).2
private def b36w : Weights := [(1156,mw309),(1157,mw307),(1159,mw319),(1160,mw320),(1162,mw321),(1164,mw290),(1167,mw271),(1168,mw322),(1171,mw272),(1172,4040066482021340303500553040),(1175,175964039860617084377003539200),(1176,mw323),(1177,66106540390793695957828460160),(1179,16689619664736869985408368640),(1180,mw290),(1183,mw271)]
private def b36wq : List (ℤ × Form) := [(mw309,RowTable.r6418.form),(mw307,RowTable.r6419.form),(mw319,RowTable.r6421.form),(mw320,RowTable.r6422.form),(mw321,RowTable.r6424.form),(mw290,RowTable.r6426.form),(mw271,RowTable.r6429.form),(mw322,RowTable.r6430.form),(mw272,RowTable.r6433.form),(4040066482021340303500553040,RowTable.r6434.form),(175964039860617084377003539200,RowTable.r6437.form),(mw323,RowTable.r6438.form),(66106540390793695957828460160,RowTable.r6439.form),(16689619664736869985408368640,RowTable.r6441.form),(mw290,RowTable.r6442.form),(mw271,RowTable.r6445.form)]
private theorem b36w_scan_active6_0 : scanOk active6_0 rows.toList 0 b36w b36wq = true := by decide +kernel
private theorem b36w_valid_active6_0 : valid rows active6_0 b36w = true := (scan_valid_pairs rows active6_0 b36w b36wq b36w_scan_active6_0).1
private theorem b36wq_eq : pairs rows b36w = b36wq := (scan_valid_pairs rows active6_0 b36w b36wq b36w_scan_active6_0).2
private def b37w : Weights := [(1184,mw322),(1185,mw276),(1186,mw272),(1188,mw290),(1191,mw271),(1192,mw322),(1195,mw272),(1196,mw324),(1198,21882324751489562602618237680),(1199,110090705143973250680134416720),(1202,109751164450710531846612802560),(1203,82909340286618138887744033520),(1204,649987487621663587714478160),(1206,mw315),(1207,mw316),(1208,mw325),(1210,12712796228998787684197780800),(1211,-18335763791825174544516030000),(1213,56926059995279702710579532800),(1214,36241819809806815723187177600),(1215,534079631843401413829128101760)]
private def b37wq : List (ℤ × Form) := [(mw322,RowTable.r6446.form),(mw276,RowTable.r6447.form),(mw272,RowTable.r6448.form),(mw290,RowTable.r6450.form),(mw271,RowTable.r6453.form),(mw322,RowTable.r6454.form),(mw272,RowTable.r6457.form),(mw324,RowTable.r6458.form),(21882324751489562602618237680,RowTable.r6460.form),(110090705143973250680134416720,RowTable.r6461.form),(109751164450710531846612802560,RowTable.r6464.form),(82909340286618138887744033520,RowTable.r6465.form),(649987487621663587714478160,RowTable.r6466.form),(mw315,RowTable.r6468.form),(mw316,RowTable.r6469.form),(mw325,RowTable.r6470.form),(12712796228998787684197780800,RowTable.r6472.form),(-18335763791825174544516030000,RowTable.r6473.form),(56926059995279702710579532800,RowTable.r6475.form),(36241819809806815723187177600,RowTable.r6476.form),(534079631843401413829128101760,RowTable.r6477.form)]
private theorem b37w_scan_active6_0 : scanOk active6_0 rows.toList 0 b37w b37wq = true := by decide +kernel
private theorem b37w_valid_active6_0 : valid rows active6_0 b37w = true := (scan_valid_pairs rows active6_0 b37w b37wq b37w_scan_active6_0).1
private theorem b37wq_eq : pairs rows b37w = b37wq := (scan_valid_pairs rows active6_0 b37w b37wq b37w_scan_active6_0).2
private def b38w : Weights := [(1216,267039815921700706914564050880),(1217,52558334634992955137798170560),(1218,100509778682597530008398650560),(1222,92517871341330100863298570560),(1223,-434724239776764734697243907200),(1224,863125992856882347670808640),(1225,mw272),(1227,-481404970557107788333773474480),(1229,-1211004839525207685657965011200),(1234,529311597602142475389882807168),(1238,48067477905268284212444123520),(1244,460009873081554917717012352)]
private def b38wq : List (ℤ × Form) := [(267039815921700706914564050880,RowTable.r6478.form),(52558334634992955137798170560,RowTable.r6479.form),(100509778682597530008398650560,RowTable.r6480.form),(92517871341330100863298570560,RowTable.r889.form),(-434724239776764734697243907200,RowTable.r6482.form),(863125992856882347670808640,RowTable.r6483.form),(mw272,RowTable.r6484.form),(-481404970557107788333773474480,RowTable.r6486.form),(-1211004839525207685657965011200,RowTable.r6488.form),(529311597602142475389882807168,RowTable.r6491.form),(48067477905268284212444123520,RowTable.r906.form),(460009873081554917717012352,RowTable.r6498.form)]
private theorem b38w_scan_active6_0 : scanOk active6_0 rows.toList 0 b38w b38wq = true := by decide +kernel
private theorem b38w_valid_active6_0 : valid rows active6_0 b38w = true := (scan_valid_pairs rows active6_0 b38w b38wq b38w_scan_active6_0).1
private theorem b38wq_eq : pairs rows b38w = b38wq := (scan_valid_pairs rows active6_0 b38w b38wq b38w_scan_active6_0).2
private def b39w : Weights := [(1353,341743577064931563737280),(1357,185394490523312650768221633600),(1358,mw272),(1368,39959536706337145725500400000),(1370,117356719357989270646269619200),(1373,-234713438715978541292539238400)]
private def b39wq : List (ℤ × Form) := [(341743577064931563737280,RowTable.r6607.form),(185394490523312650768221633600,RowTable.r1025.form),(mw272,RowTable.r1026.form),(39959536706337145725500400000,RowTable.r1036.form),(117356719357989270646269619200,RowTable.r1038.form),(-234713438715978541292539238400,RowTable.r1041.form)]
private theorem b39w_scan_active6_0 : scanOk active6_0 rows.toList 0 b39w b39wq = true := by decide +kernel
private theorem b39w_valid_active6_0 : valid rows active6_0 b39w = true := (scan_valid_pairs rows active6_0 b39w b39wq b39w_scan_active6_0).1
private theorem b39wq_eq : pairs rows b39w = b39wq := (scan_valid_pairs rows active6_0 b39w b39wq b39w_scan_active6_0).2
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6_0 (b0w ++ (b1w ++ (b2w ++ (b3w ++ (b4w ++ (b5w ++ (b6w ++ (b7w ++ (b8w ++ (b9w ++ (b10w ++ (b11w ++ (b12w ++ (b13w ++ (b14w ++ (b15w ++ (b16w ++ (b17w ++ (b18w ++ (b19w ++ (b20w ++ (b21w ++ (b22w ++ (b23w ++ (b24w ++ (b25w ++ (b26w ++ (b27w ++ (b28w ++ (b29w ++ (b30w ++ (b31w ++ (b32w ++ (b33w ++ (b34w ++ (b35w ++ (b36w ++ (b37w ++ (b38w ++ (b39w))))))))))))))))))))))))))))))))))))))))
    (b0wq ++ (b1wq ++ (b2wq ++ (b3wq ++ (b4wq ++ (b5wq ++ (b6wq ++ (b7wq ++ (b8wq ++ (b9wq ++ (b10wq ++ (b11wq ++ (b12wq ++ (b13wq ++ (b14wq ++ (b15wq ++ (b16wq ++ (b17wq ++ (b18wq ++ (b19wq ++ (b20wq ++ (b21wq ++ (b22wq ++ (b23wq ++ (b24wq ++ (b25wq ++ (b26wq ++ (b27wq ++ (b28wq ++ (b29wq ++ (b30wq ++ (b31wq ++ (b32wq ++ (b33wq ++ (b34wq ++ (b35wq ++ (b36wq ++ (b37wq ++ (b38wq ++ (b39wq))))))))))))))))))))))))))))))))))))))))
    481409624687450220393213812830080 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨b0w_valid_active6_0, b1w_valid_active6_0, b2w_valid_active6_0, b3w_valid_active6_0, b4w_valid_active6_0, b5w_valid_active6_0, b6w_valid_active6_0, b7w_valid_active6_0, b8w_valid_active6_0, b9w_valid_active6_0, b10w_valid_active6_0, b11w_valid_active6_0, b12w_valid_active6_0, b13w_valid_active6_0, b14w_valid_active6_0, b15w_valid_active6_0, b16w_valid_active6_0, b17w_valid_active6_0, b18w_valid_active6_0, b19w_valid_active6_0, b20w_valid_active6_0, b21w_valid_active6_0, b22w_valid_active6_0, b23w_valid_active6_0, b24w_valid_active6_0, b25w_valid_active6_0, b26w_valid_active6_0, b27w_valid_active6_0, b28w_valid_active6_0, b29w_valid_active6_0, b30w_valid_active6_0, b31w_valid_active6_0, b32w_valid_active6_0, b33w_valid_active6_0, b34w_valid_active6_0, b35w_valid_active6_0, b36w_valid_active6_0, b37w_valid_active6_0, b38w_valid_active6_0, b39w_valid_active6_0⟩)
    (by simp only [pairs_append, b0wq_eq, b1wq_eq, b2wq_eq, b3wq_eq, b4wq_eq, b5wq_eq, b6wq_eq, b7wq_eq, b8wq_eq, b9wq_eq, b10wq_eq, b11wq_eq, b12wq_eq, b13wq_eq, b14wq_eq, b15wq_eq, b16wq_eq, b17wq_eq, b18wq_eq, b19wq_eq, b20wq_eq, b21wq_eq, b22wq_eq, b23wq_eq, b24wq_eq, b25wq_eq, b26wq_eq, b27wq_eq, b28wq_eq, b29wq_eq, b30wq_eq, b31wq_eq, b32wq_eq, b33wq_eq, b34wq_eq, b35wq_eq, b36wq_eq, b37wq_eq, b38wq_eq, b39wq_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j4_W.case6_0

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j4_W.case6_1
abbrev SatisfiesCase (x : ℕ → ℚ) : Prop := ∀ i, active6_1 i = true → Holds x i
private def b38w : Weights := [(1216,mw249),(1217,mw157),(1218,mw4),(1219,1143510518059090490717879802240),(1220,mw6),(1221,mw251),(1222,mw259),(1223,mw252),(1224,mw131),(1225,mw6),(1227,mw253),(1229,mw254),(1234,mw255),(1238,mw256),(1244,mw257)]
private def b38wq : List (ℤ × Form) := [(mw249,RowTable.r6478.form),(mw157,RowTable.r6479.form),(mw4,RowTable.r6480.form),(1143510518059090490717879802240,RowTable.r886.form),(mw6,RowTable.r887.form),(mw251,RowTable.r6481.form),(mw259,RowTable.r889.form),(mw252,RowTable.r6482.form),(mw131,RowTable.r6483.form),(mw6,RowTable.r6484.form),(mw253,RowTable.r6486.form),(mw254,RowTable.r6488.form),(mw255,RowTable.r6491.form),(mw256,RowTable.r906.form),(mw257,RowTable.r6498.form)]
private theorem b38w_scan_active6_1 : scanOk active6_1 rows.toList 0 b38w b38wq = true := by decide +kernel
private theorem b38w_valid_active6_1 : valid rows active6_1 b38w = true := (scan_valid_pairs rows active6_1 b38w b38wq b38w_scan_active6_1).1
private theorem b38wq_eq : pairs rows b38w = b38wq := (scan_valid_pairs rows active6_1 b38w b38wq b38w_scan_active6_1).2
private def b39w : Weights := [(1353,mw258),(1359,mw95),(1370,mw259),(1373,mw267)]
private def b39wq : List (ℤ × Form) := [(mw258,RowTable.r6607.form),(mw95,RowTable.r1027.form),(mw259,RowTable.r1038.form),(mw267,RowTable.r1041.form)]
private theorem b39w_scan_active6_1 : scanOk active6_1 rows.toList 0 b39w b39wq = true := by decide +kernel
private theorem b39w_valid_active6_1 : valid rows active6_1 b39w = true := (scan_valid_pairs rows active6_1 b39w b39wq b39w_scan_active6_1).1
private theorem b39wq_eq : pairs rows b39w = b39wq := (scan_valid_pairs rows active6_1 b39w b39wq b39w_scan_active6_1).2
private theorem mono : ∀ i, common i = true → active6_1 i = true := by
  intro i hi; change (common i || _) = true; simp [hi]
theorem infeasible (x : ℕ → ℚ) (hx : x 0 = 1) (h : SatisfiesCase x) : False :=
  checked_lin2 rows active6_1 (wb0 ++ (wb1 ++ (wb45 ++ (wb3 ++ (wb4 ++ (wb5 ++ (wb6 ++ (wb7 ++ (wb8 ++ (wb9 ++ (wb10 ++ (wb46 ++ (wb12 ++ (wb13 ++ (wb40 ++ (wb41 ++ (wb42 ++ (wb17 ++ (wb18 ++ (wb43 ++ (wb20 ++ (wb21 ++ (wb22 ++ (wb23 ++ (wb24 ++ (wb25 ++ (wb26 ++ (wb27 ++ (wb28 ++ (wb44 ++ (wb30 ++ (wb47 ++ (wb32 ++ (wb33 ++ (wb34 ++ (wb35 ++ (wb36 ++ (wb37 ++ (b38w ++ (b39w))))))))))))))))))))))))))))))))))))))))
    (wb0q ++ (wb1q ++ (wb45q ++ (wb3q ++ (wb4q ++ (wb5q ++ (wb6q ++ (wb7q ++ (wb8q ++ (wb9q ++ (wb10q ++ (wb46q ++ (wb12q ++ (wb13q ++ (wb40q ++ (wb41q ++ (wb42q ++ (wb17q ++ (wb18q ++ (wb43q ++ (wb20q ++ (wb21q ++ (wb22q ++ (wb23q ++ (wb24q ++ (wb25q ++ (wb26q ++ (wb27q ++ (wb28q ++ (wb44q ++ (wb30q ++ (wb47q ++ (wb32q ++ (wb33q ++ (wb34q ++ (wb35q ++ (wb36q ++ (wb37q ++ (b38wq ++ (b39wq))))))))))))))))))))))))))))))))))))))))
    1711540235387377854904674490123200 x hx h (by decide)
    (by simp only [valid_append, Bool.and_eq_true]; exact ⟨valid_mono rows mono wb0 wb0_valid_common, valid_mono rows mono wb1 wb1_valid_common, valid_mono rows mono wb45 wb45_valid_common, valid_mono rows mono wb3 wb3_valid_common, valid_mono rows mono wb4 wb4_valid_common, valid_mono rows mono wb5 wb5_valid_common, valid_mono rows mono wb6 wb6_valid_common, valid_mono rows mono wb7 wb7_valid_common, valid_mono rows mono wb8 wb8_valid_common, valid_mono rows mono wb9 wb9_valid_common, valid_mono rows mono wb10 wb10_valid_common, valid_mono rows mono wb46 wb46_valid_common, valid_mono rows mono wb12 wb12_valid_common, valid_mono rows mono wb13 wb13_valid_common, valid_mono rows mono wb40 wb40_valid_common, valid_mono rows mono wb41 wb41_valid_common, valid_mono rows mono wb42 wb42_valid_common, valid_mono rows mono wb17 wb17_valid_common, valid_mono rows mono wb18 wb18_valid_common, valid_mono rows mono wb43 wb43_valid_common, valid_mono rows mono wb20 wb20_valid_common, valid_mono rows mono wb21 wb21_valid_common, valid_mono rows mono wb22 wb22_valid_common, valid_mono rows mono wb23 wb23_valid_common, valid_mono rows mono wb24 wb24_valid_common, valid_mono rows mono wb25 wb25_valid_common, valid_mono rows mono wb26 wb26_valid_common, valid_mono rows mono wb27 wb27_valid_common, valid_mono rows mono wb28 wb28_valid_common, valid_mono rows mono wb44 wb44_valid_common, valid_mono rows mono wb30 wb30_valid_common, valid_mono rows mono wb47 wb47_valid_common, valid_mono rows mono wb32 wb32_valid_common, valid_mono rows mono wb33 wb33_valid_common, valid_mono rows mono wb34 wb34_valid_common, valid_mono rows mono wb35 wb35_valid_common, valid_mono rows mono wb36 wb36_valid_common, valid_mono rows mono wb37 wb37_valid_common, b38w_valid_active6_1, b39w_valid_active6_1⟩)
    (by simp only [pairs_append, wb0q_eq, wb1q_eq, wb45q_eq, wb3q_eq, wb4q_eq, wb5q_eq, wb6q_eq, wb7q_eq, wb8q_eq, wb9q_eq, wb10q_eq, wb46q_eq, wb12q_eq, wb13q_eq, wb40q_eq, wb41q_eq, wb42q_eq, wb17q_eq, wb18q_eq, wb43q_eq, wb20q_eq, wb21q_eq, wb22q_eq, wb23q_eq, wb24q_eq, wb25q_eq, wb26q_eq, wb27q_eq, wb28q_eq, wb44q_eq, wb30q_eq, wb47q_eq, wb32q_eq, wb33q_eq, wb34q_eq, wb35q_eq, wb36q_eq, wb37q_eq, b38wq_eq, b39wq_eq])
    (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j4_W.case6_1

end Merged_BetaKernel_j4_W_6_0

-- merged module BetaKernel_j4_W_all
section Merged_BetaKernel_j4_W_all
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel.j4_W
theorem infeasible (branch : Fin 14) (x : ℕ → ℚ) (hx : x 0 = 1) (h : Satisfies branch x) : False := by
  fin_cases branch
  · exact case0_0.infeasible x hx h
  · exact case0_1.infeasible x hx h
  · exact case1_0.infeasible x hx h
  · exact case1_1.infeasible x hx h
  · exact case2_0.infeasible x hx h
  · exact case2_1.infeasible x hx h
  · exact case3_0.infeasible x hx h
  · exact case3_1.infeasible x hx h
  · exact case4_0.infeasible x hx h
  · exact case4_1.infeasible x hx h
  · exact case5_0.infeasible x hx h
  · exact case5_1.infeasible x hx h
  · exact case6_0.infeasible x hx h
  · exact case6_1.infeasible x hx h
end ProximityPrize.SubmissionBinaryLower.BetaKernel.j4_W

end Merged_BetaKernel_j4_W_all

-- merged module BetaKernelAll
section Merged_BetaKernelAll
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

namespace ProximityPrize.SubmissionBinaryLower.BetaKernel
inductive Model where
  | j0
  | j1_force1
  | j1_force3
  | j1_residue_0
  | j1_residue_1
  | j1_residue_2
  | j2_I
  | j2_P3
  | j3_I
  | j4_W
def Satisfies (model : Model) : Fin 14 → (ℕ → ℚ) → Prop :=
  match model with
  | .j0 => j0.Satisfies
  | .j1_force1 => j1_force1.Satisfies
  | .j1_force3 => j1_force3.Satisfies
  | .j1_residue_0 => j1_residue_0.Satisfies
  | .j1_residue_1 => j1_residue_1.Satisfies
  | .j1_residue_2 => j1_residue_2.Satisfies
  | .j2_I => j2_I.Satisfies
  | .j2_P3 => j2_P3.Satisfies
  | .j3_I => j3_I.Satisfies
  | .j4_W => j4_W.Satisfies
theorem infeasible (model : Model) (branch : Fin 14) (x : ℕ → ℚ) (hx : x 0 = 1)
    (h : Satisfies model branch x) : False := by
  cases model
  · change j0.Satisfies branch x at h
    exact j0.infeasible branch x hx h
  · change j1_force1.Satisfies branch x at h
    exact j1_force1.infeasible branch x hx h
  · change j1_force3.Satisfies branch x at h
    exact j1_force3.infeasible branch x hx h
  · change j1_residue_0.Satisfies branch x at h
    exact j1_residue_0.infeasible branch x hx h
  · change j1_residue_1.Satisfies branch x at h
    exact j1_residue_1.infeasible branch x hx h
  · change j1_residue_2.Satisfies branch x at h
    exact j1_residue_2.infeasible branch x hx h
  · change j2_I.Satisfies branch x at h
    exact j2_I.infeasible branch x hx h
  · change j2_P3.Satisfies branch x at h
    exact j2_P3.infeasible branch x hx h
  · change j3_I.Satisfies branch x at h
    exact j3_I.infeasible branch x hx h
  · change j4_W.Satisfies branch x at h
    exact j4_W.infeasible branch x hx h
end ProximityPrize.SubmissionBinaryLower.BetaKernel

end Merged_BetaKernelAll
