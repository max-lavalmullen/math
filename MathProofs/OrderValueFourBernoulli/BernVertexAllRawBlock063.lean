import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r10110101 : BernAllVtxCert := (.splitE (.splitP .sym .sym) (.vertex 2881355263))
theorem AllVertexPart_r10110101 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩,⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r10110101 _ (by decide +kernel)
#print axioms AllVertexPart_r10110101
private def cert_AllVertexPart_r1011011 : BernAllVtxCert := .sym
theorem AllVertexPart_r1011011 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩,⟨211106232532992,281474976710656⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1011011 _ (by decide +kernel)
#print axioms AllVertexPart_r1011011
private def cert_AllVertexPart_r10111 : BernAllVtxCert := (.splitP .sym (.splitQ (.splitZ (.splitE (.splitP .sym (.vertex 2948464127)) .sym) (.vertex 2881355263)) .sym))
theorem AllVertexPart_r10111 : eq4AllCover ⟨⟨211106232532992,281474976710656⟩,⟨0,140737488355328⟩,⟨140737488355328,281474976710656⟩,⟨140737488355328,281474976710656⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r10111 _ (by decide +kernel)
#print axioms AllVertexPart_r10111
private def cert_AllVertexPart_r1100000 : BernAllVtxCert := .sym
theorem AllVertexPart_r1100000 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1100000 _ (by decide +kernel)
#print axioms AllVertexPart_r1100000
private def cert_AllVertexPart_r11000010 : BernAllVtxCert := (.splitE (.splitP (.splitQ .sym (.vertex 1995964415)) (.vertex 1459092479)) .sym)
theorem AllVertexPart_r11000010 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r11000010 _ (by decide +kernel)
#print axioms AllVertexPart_r11000010
end FourBernoulliIntervals
