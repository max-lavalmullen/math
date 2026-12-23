import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r11000011 : BernAllVtxCert := (.splitE (.splitP (.splitQ .sym (.splitZ (.vertex 1996488703) (.vertex 4294967295))) (.splitQ .sym (.splitZ (.vertex 1593834495) (.vertex 3724540927)))) .sym)
theorem AllVertexPart_r11000011 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r11000011 _ (by decide +kernel)
#print axioms AllVertexPart_r11000011
private def cert_AllVertexPart_r110001 : BernAllVtxCert := (.splitQ .sym (.splitZ (.splitE (.vertex 1425275903) .sym) (.splitE (.splitP (.splitQ .sym (.splitZ (.vertex 1560017919) .sym)) .sym) .sym)))
theorem AllVertexPart_r110001 : eq4AllCover ⟨⟨140737488355328,211106232532992⟩,⟨211106232532992,281474976710656⟩,⟨0,140737488355328⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r110001 _ (by decide +kernel)
#print axioms AllVertexPart_r110001
private def cert_AllVertexPart_r11001 : BernAllVtxCert := .sym
theorem AllVertexPart_r11001 : eq4AllCover ⟨⟨211106232532992,281474976710656⟩,⟨140737488355328,281474976710656⟩,⟨0,140737488355328⟩,⟨0,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r11001 _ (by decide +kernel)
#print axioms AllVertexPart_r11001
end FourBernoulliIntervals
