import PPT.Five.Arithmetic

namespace PPT.Five
open PPT.Finite (Box Axis Point Inside Descends splitBox)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem frontier37 : LocalCover 1 ⟨3/128,7/256,77/96,49/60,35/64,5/8⟩ := coverOfChecked ⟨decode "XBDXbaaDaaBbE", by decide +kernel⟩
theorem frontier38 : LocalCover 1 ⟨7/256,1/32,63/80,49/60,35/64,5/8⟩ := coverOfChecked ⟨decode "DXBDebDbaBDbaaa", by decide +kernel⟩
end PPT.Five
