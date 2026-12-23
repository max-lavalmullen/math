import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r11101110111011 : BernAllVtxCert := (.splitQ (.splitZ (.vertex 1153432063) (.vertex 3451517439)) (.splitZ (.splitE (.vertex 510915583) (.splitP (.vertex 599653887) (.splitQ (.vertex 1304033791) (.vertex 2302279679)))) (.vertex 2302279679)))
theorem AllVertexPart_r11101110111011 : eq4AllCover ⟨⟨263882790666240,281474976710656⟩,⟨263882790666240,281474976710656⟩,⟨246290604621824,281474976710656⟩,⟨0,35184372088832⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r11101110111011 _ (by decide +kernel)
#print axioms AllVertexPart_r11101110111011
private def cert_AllVertexPart_r111011101111 : BernAllVtxCert := (.vertex 2302279679)
theorem AllVertexPart_r111011101111 : eq4AllCover ⟨⟨246290604621824,281474976710656⟩,⟨246290604621824,281474976710656⟩,⟨246290604621824,281474976710656⟩,⟨35184372088832,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111011101111 _ (by decide +kernel)
#print axioms AllVertexPart_r111011101111
private def cert_AllVertexPart_r111011110 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.splitE (.splitP (.vertex 2340421631) .sym) (.splitP (.vertex 2336095743) .sym)) .sym) (.vertex 2340026367)) .sym)
theorem AllVertexPart_r111011110 : eq4AllCover ⟨⟨211106232532992,246290604621824⟩,⟨211106232532992,281474976710656⟩,⟨211106232532992,281474976710656⟩,⟨70368744177664,140737488355328⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r111011110 _ (by decide +kernel)
#print axioms AllVertexPart_r111011110
end FourBernoulliIntervals
