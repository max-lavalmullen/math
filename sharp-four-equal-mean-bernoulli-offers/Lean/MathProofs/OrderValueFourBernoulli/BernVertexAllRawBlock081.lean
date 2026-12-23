import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r111011000 : BernAllVtxCert := (.splitP (.splitQ .sym (.splitZ (.vertex 1190656511) (.splitE (.splitP (.vertex 1191182335) (.vertex 1157364735)) .sym))) (.splitQ .sym (.splitZ (.vertex 1156840447) (.vertex 1287388159))))
theorem AllVertexPart_r111011000 : eq4AllCover ⟨⟨211106232532992,246290604621824⟩,⟨211106232532992,281474976710656⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111011000 _ (by decide +kernel)
#print axioms AllVertexPart_r111011000
private def cert_AllVertexPart_r111011001 : BernAllVtxCert := .sym
theorem AllVertexPart_r111011001 : eq4AllCover ⟨⟨246290604621824,281474976710656⟩,⟨211106232532992,281474976710656⟩,⟨140737488355328,211106232532992⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111011001 _ (by decide +kernel)
#print axioms AllVertexPart_r111011001
private def cert_AllVertexPart_r11101101 : BernAllVtxCert := (.splitE (.splitP (.splitQ .sym (.splitZ (.vertex 3451517439) .sym)) .sym) .sym)
theorem AllVertexPart_r11101101 : eq4AllCover ⟨⟨211106232532992,281474976710656⟩,⟨211106232532992,281474976710656⟩,⟨140737488355328,211106232532992⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r11101101 _ (by decide +kernel)
#print axioms AllVertexPart_r11101101
end FourBernoulliIntervals
