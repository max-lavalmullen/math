import MathProofs.OrderValueFourBernoulli.BernVertexAllRawCert
namespace FourBernoulliIntervals
set_option maxHeartbeats 800000000
set_option maxRecDepth 100000
private def cert_AllVertexPart_r1110111001011 : BernAllVtxCert := (.splitP (.splitQ (.splitZ (.vertex 1287388159) .sym) (.splitZ (.vertex 3724278783) .sym)) .sym)
theorem AllVertexPart_r1110111001011 : eq4AllCover ⟨⟨228698418577408,246290604621824⟩,⟨246290604621824,281474976710656⟩,⟨211106232532992,246290604621824⟩,⟨35184372088832,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r1110111001011 _ (by decide +kernel)
#print axioms AllVertexPart_r1110111001011
private def cert_AllVertexPart_r11101110011 : BernAllVtxCert := (.splitZ (.vertex 510915583) (.vertex 2575037439))
theorem AllVertexPart_r11101110011 : eq4AllCover ⟨⟨211106232532992,246290604621824⟩,⟨246290604621824,281474976710656⟩,⟨246290604621824,281474976710656⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r11101110011 _ (by decide +kernel)
#print axioms AllVertexPart_r11101110011
private def cert_AllVertexPart_r11101110100 : BernAllVtxCert := (.splitZ (.vertex 1723203071) (.splitE (.splitP (.splitQ .sym (.splitZ (.vertex 599653887) (.vertex 2881355263))) (.splitQ .sym (.splitZ (.vertex 4022205951) (.vertex 2310929919)))) .sym))
theorem AllVertexPart_r11101110100 : eq4AllCover ⟨⟨246290604621824,281474976710656⟩,⟨211106232532992,246290604621824⟩,⟨211106232532992,246290604621824⟩,⟨0,70368744177664⟩⟩ := BernAllVtxCert.rawSound cert_AllVertexPart_r11101110100 _ (by decide +kernel)
#print axioms AllVertexPart_r11101110100
end FourBernoulliIntervals
