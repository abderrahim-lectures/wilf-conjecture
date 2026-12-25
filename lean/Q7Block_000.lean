import Q7Checker

namespace GeneralProfilesD7

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def q7Block_000 : ProfileBlock :=
  { n := 6, p := [1,0,0,0,5], raw := [(2, 10, 0, 15), (3, 15, 0, 35), (4, 20, 0, 70), (5, 25, 0, 126), (6, 30, 0, 210), (7, 35, 0, 330)], recs := [
    { cell := 0, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 486, lowD := 1 },
    { cell := 1, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 487, lowD := 1 },
    { cell := 2, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2436, lowD := 5 },
    { cell := 3, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 975, lowD := 2 },
    { cell := 4, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 488, lowD := 1 },
    { cell := 5, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2442, lowD := 5 },
    { cell := 6, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 489, lowD := 1 },
    { cell := 7, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2448, lowD := 5 },
    { cell := 8, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 490, lowD := 1 },
    { cell := 9, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 981, lowD := 2 },
    { cell := 10, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2454, lowD := 5 },
    { cell := 11, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 491, lowD := 1 },
    { cell := 12, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 486, lowD := 1 },
    { cell := 13, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 487, lowD := 1 },
    { cell := 14, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2436, lowD := 5 },
    { cell := 15, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 975, lowD := 2 },
    { cell := 16, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 488, lowD := 1 },
    { cell := 17, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2442, lowD := 5 },
    { cell := 18, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 489, lowD := 1 },
    { cell := 19, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2448, lowD := 5 },
    { cell := 20, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 490, lowD := 1 },
    { cell := 21, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 981, lowD := 2 },
    { cell := 22, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 2454, lowD := 5 },
    { cell := 23, L := 1, typeW := [], rsumW := [0,0,0,0,0,0], hW := [[], [], [], [], [], []], lowN := 491, lowD := 1 }
  ] }

theorem q7Block_000_ok : checkBlock q7Block_000 = true := rfl

end GeneralProfilesD7
